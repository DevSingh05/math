# GAP 4 with SmallGrp. Directly tests full automorphism group generators.
# Usage: gap -q verify.g   (about 50 seconds)
DirectPieces := function(G)
    local normals, A, B;
    normals := Filtered(NormalSubgroups(G), H -> Size(H)>1 and Size(H)<Size(G));
    for A in normals do
        for B in normals do
            if Size(A)*Size(B)=Size(G) and Size(Intersection(A,B))=1 then
                return Concatenation(DirectPieces(A), DirectPieces(B));
            fi;
        od;
    od;
    return [G];
end;;

FixedByGenerators := function(H, autos)
    return ForAll(autos, f -> ForAll(GeneratorsOfGroup(H), h -> Image(f,h) in H));
end;;

ProductSubgroup := function(K,H,n)
    local gens, i, emb;
    gens := [];
    for i in [1..n] do
        emb := Embedding(K,i);
        Append(gens, List(GeneratorsOfGroup(H), h -> Image(emb,h)));
    od;
    return Subgroup(K,gens);
end;;

CheckOne := function(G)
    local parts, maps, aut, square, cube, a2, a3, H, H2, H3, pred, direct,
          subgroups, yes;
    parts := DirectPieces(G);
    maps := AllHomomorphisms(G,Centre(G));
    aut := GeneratorsOfGroup(AutomorphismGroup(G));
    square := DirectProduct(G,G);
    cube := DirectProduct(G,G,G);
    a2 := GeneratorsOfGroup(AutomorphismGroup(square));
    a3 := GeneratorsOfGroup(AutomorphismGroup(cube));
    subgroups := AllSubgroups(G);
    yes := 0;
    for H in subgroups do
        pred := FixedByGenerators(H,aut)
                and Product(parts,A->Size(Intersection(A,H)))=Size(H)
                and ForAll(maps,f->ForAll(GeneratorsOfGroup(H),h->Image(f,h) in H));
        H2 := ProductSubgroup(square,H,2);
        direct := FixedByGenerators(H2,a2);
        if pred <> direct then Error("criterion disagrees at ",IdGroup(G)," ",H); fi;
        if direct then
            H3 := ProductSubgroup(cube,H,3);
            if not FixedByGenerators(H3,a3) then Error("cube failure at ",IdGroup(G)); fi;
            yes := yes+1;
        fi;
    od;
    Print(IdGroup(G), " subgroups=",Length(subgroups)," square-positive=",yes,"\n");
end;;

for ord in [1..16] do
    for idx in [1..NumberSmallGroups(ord)] do CheckOne(SmallGroup(ord,idx)); od;
od;
Print("All groups of orders 1 through 16 passed.\n");
QUIT;
