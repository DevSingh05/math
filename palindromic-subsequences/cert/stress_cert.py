import sys,json
sys.argv=["verify_cert.py","cert_W.json","1","1"]
import importlib.util
spec=importlib.util.spec_from_file_location("vc","verify_cert.py"); vc=importlib.util.module_from_spec(spec); spec.loader.exec_module(vc)
for m in (13,17,25,40,64):
    tot=sum(vc.part1(m,st) for st in vc.C["stairs"].values())
    print("structural conditions (C1)-(C3) hold at m =",m,"(",tot,"inequalities )",flush=True)
