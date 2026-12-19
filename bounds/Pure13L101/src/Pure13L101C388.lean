import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27417 : Forces 13 101 9 [1,5,0,0,4,0,2,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59193 : Forces 13 101 10 [1,5,8,0,4,0,2,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step59194 : Forces 13 101 10 [1,5,8,9,4,0,2,0,0,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step59195 : Forces 13 101 10 [1,5,8,0,4,9,2,0,0,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step267007 : Forces 13 101 13 [1,5,8,0,4,0,2,9,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step267008 : Forces 13 101 13 [1,5,8,12,4,0,2,9,0,0,7,3] [] Required := by
  refine priced 5000 [(156,p 0x1964c4a05a4e4483143988),(469,p 0x1964a4a04a4e4483143988)] ?_
  decide +kernel

theorem step267009 : Forces 13 101 13 [1,5,8,0,4,12,2,9,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step433707 : Forces 13 101 16 [1,5,8,0,4,0,2,9,12,0,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step433708 : Forces 13 101 16 [1,5,8,15,4,0,2,9,12,0,7,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step433709 : Forces 13 101 16 [1,5,8,0,4,15,2,9,12,0,7,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step445045 : Forces 13 101 17 [1,5,8,0,4,0,2,9,12,15,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445046 : Forces 13 101 17 [1,5,8,16,4,0,2,9,12,15,7,3] [] Required := by
  refine collision 0 5 8 11 34 ?_
  decide +kernel

theorem step445047 : Forces 13 101 17 [1,5,8,0,4,16,2,9,12,15,7,3] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step433710 : Forces 13 101 16 [1,5,8,0,4,0,2,9,12,15,7,3] [] Required := by
  refine splitGap ?_ step445045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445046⟩, True.intro⟩, step445047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407750 : Forces 13 101 15 [1,5,8,0,4,0,2,9,12,0,7,3] [] Required := by
  refine splitGap ?_ step433707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433708⟩, True.intro⟩, step433709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356699 : Forces 13 101 14 [1,5,8,0,4,0,2,9,12,0,7,3] [] Required := by
  refine advance 0 3 ?_ step407750
  decide +kernel

theorem step267010 : Forces 13 101 13 [1,5,8,0,4,0,2,9,12,0,7,3] [] Required := by
  refine advance 1 3 ?_ step356699
  decide +kernel

theorem step433711 : Forces 13 101 16 [1,5,8,0,4,0,2,9,0,12,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433712 : Forces 13 101 16 [1,5,8,15,4,0,2,9,0,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step433713 : Forces 13 101 16 [1,5,8,0,4,15,2,9,0,12,7,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step445048 : Forces 13 101 17 [1,5,8,0,4,0,2,9,15,12,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445049 : Forces 13 101 17 [1,5,8,16,4,0,2,9,15,12,7,3] [] Required := by
  refine collision 0 5 8 11 34 ?_
  decide +kernel

theorem step445050 : Forces 13 101 17 [1,5,8,0,4,16,2,9,15,12,7,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step433714 : Forces 13 101 16 [1,5,8,0,4,0,2,9,15,12,7,3] [] Required := by
  refine splitGap ?_ step445048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445049⟩, True.intro⟩, step445050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407751 : Forces 13 101 15 [1,5,8,0,4,0,2,9,0,12,7,3] [] Required := by
  refine splitGap ?_ step433711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433712⟩, True.intro⟩, step433713⟩, True.intro⟩, True.intro⟩, step433714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356700 : Forces 13 101 14 [1,5,8,0,4,0,2,9,0,12,7,3] [] Required := by
  refine advance 0 3 ?_ step407751
  decide +kernel

theorem step267011 : Forces 13 101 13 [1,5,8,0,4,0,2,9,0,12,7,3] [] Required := by
  refine advance 1 3 ?_ step356700
  decide +kernel

theorem step179078 : Forces 13 101 12 [1,5,8,0,4,0,2,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step267007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267008⟩, True.intro⟩, step267009⟩, True.intro⟩, True.intro⟩, step267010⟩, step267011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111620 : Forces 13 101 11 [1,5,8,0,4,0,2,9,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step179078
  decide +kernel

theorem step59196 : Forces 13 101 10 [1,5,8,0,4,0,2,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111620
  decide +kernel

theorem step179079 : Forces 13 101 12 [1,5,8,0,4,0,2,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179080 : Forces 13 101 12 [1,5,8,11,4,0,2,0,9,0,7,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179081 : Forces 13 101 12 [1,5,8,0,4,11,2,0,9,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179082 : Forces 13 101 12 [1,5,8,0,4,0,2,11,9,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step267012 : Forces 13 101 13 [1,5,8,0,4,0,2,0,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step267013 : Forces 13 101 13 [1,5,8,12,4,0,2,0,9,11,7,3] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step267014 : Forces 13 101 13 [1,5,8,0,4,12,2,0,9,11,7,3] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step267015 : Forces 13 101 13 [1,5,8,0,4,0,2,12,9,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step179083 : Forces 13 101 12 [1,5,8,0,4,0,2,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step267012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267013⟩, True.intro⟩, step267014⟩, True.intro⟩, step267015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111621 : Forces 13 101 11 [1,5,8,0,4,0,2,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step179079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179080⟩, True.intro⟩, step179081⟩, True.intro⟩, step179082⟩, True.intro⟩, step179083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59197 : Forces 13 101 10 [1,5,8,0,4,0,2,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111621
  decide +kernel

theorem step179084 : Forces 13 101 12 [1,5,8,0,4,0,2,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step179085 : Forces 13 101 12 [1,5,8,11,4,0,2,0,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179086 : Forces 13 101 12 [1,5,8,0,4,11,2,0,0,9,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179087 : Forces 13 101 12 [1,5,8,0,4,0,2,11,0,9,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step267016 : Forces 13 101 13 [1,5,8,0,4,0,2,0,11,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step267017 : Forces 13 101 13 [1,5,8,12,4,0,2,0,11,9,7,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step267018 : Forces 13 101 13 [1,5,8,0,4,12,2,0,11,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step267019 : Forces 13 101 13 [1,5,8,0,4,0,2,12,11,9,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step179088 : Forces 13 101 12 [1,5,8,0,4,0,2,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step267016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267017⟩, True.intro⟩, step267018⟩, True.intro⟩, step267019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111622 : Forces 13 101 11 [1,5,8,0,4,0,2,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step179084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179085⟩, True.intro⟩, step179086⟩, True.intro⟩, step179087⟩, step179088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59198 : Forces 13 101 10 [1,5,8,0,4,0,2,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step111622
  decide +kernel

theorem step27418 : Forces 13 101 9 [1,5,8,0,4,0,2,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step59193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59194⟩, True.intro⟩, step59195⟩, True.intro⟩, step59196⟩, step59197⟩, step59198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27419 : Forces 13 101 9 [1,5,0,8,4,0,2,0,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x32caa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step27420 : Forces 13 101 9 [1,5,0,0,4,8,2,0,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27421 : Forces 13 101 9 [1,5,0,0,4,0,2,8,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step59199 : Forces 13 101 10 [1,5,0,0,4,0,2,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179089 : Forces 13 101 12 [1,5,9,0,4,0,2,0,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179090 : Forces 13 101 12 [1,5,9,11,4,0,2,0,8,0,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step179091 : Forces 13 101 12 [1,5,9,0,4,11,2,0,8,0,7,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step267020 : Forces 13 101 13 [1,5,9,0,4,0,2,11,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267021 : Forces 13 101 13 [1,5,9,12,4,0,2,11,8,0,7,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step267022 : Forces 13 101 13 [1,5,9,0,4,12,2,11,8,0,7,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step267023 : Forces 13 101 13 [1,5,9,0,4,0,2,11,8,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step179092 : Forces 13 101 12 [1,5,9,0,4,0,2,11,8,0,7,3] [] Required := by
  refine splitGap ?_ step267020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267021⟩, True.intro⟩, step267022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267024 : Forces 13 101 13 [1,5,9,0,4,0,2,0,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step267025 : Forces 13 101 13 [1,5,9,12,4,0,2,0,8,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step267026 : Forces 13 101 13 [1,5,9,0,4,12,2,0,8,11,7,3] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step267027 : Forces 13 101 13 [1,5,9,0,4,0,2,12,8,11,7,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step179093 : Forces 13 101 12 [1,5,9,0,4,0,2,0,8,11,7,3] [] Required := by
  refine splitGap ?_ step267024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267025⟩, True.intro⟩, step267026⟩, True.intro⟩, step267027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111623 : Forces 13 101 11 [1,5,9,0,4,0,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step179089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179090⟩, True.intro⟩, step179091⟩, True.intro⟩, step179092⟩, True.intro⟩, step179093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59200 : Forces 13 101 10 [1,5,9,0,4,0,2,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111623
  decide +kernel

theorem step59201 : Forces 13 101 10 [1,5,0,9,4,0,2,0,8,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step59202 : Forces 13 101 10 [1,5,0,0,4,9,2,0,8,0,7,3] [] Required := by
  refine priced 40 [(2,p 0x19314932620e29061482913c718838c2),(3,p 0x64a524890838b1c318818c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step59203 : Forces 13 101 10 [1,5,0,0,4,0,2,9,8,0,7,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x19314914a40a51c992628f2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step179094 : Forces 13 101 12 [1,5,0,0,4,0,2,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179095 : Forces 13 101 12 [1,5,11,0,4,0,2,0,8,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step267028 : Forces 13 101 13 [1,5,0,11,4,0,2,0,8,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267029 : Forces 13 101 13 [1,5,12,11,4,0,2,0,8,9,7,3] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step267030 : Forces 13 101 13 [1,5,0,11,4,12,2,0,8,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step267031 : Forces 13 101 13 [1,5,0,11,4,0,2,12,8,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step179096 : Forces 13 101 12 [1,5,0,11,4,0,2,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step267028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267029⟩, True.intro⟩, True.intro⟩, step267030⟩, True.intro⟩, step267031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179097 : Forces 13 101 12 [1,5,0,0,4,11,2,0,8,9,7,3] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step179098 : Forces 13 101 12 [1,5,0,0,4,0,2,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111624 : Forces 13 101 11 [1,5,0,0,4,0,2,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step179094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179095⟩, step179096⟩, True.intro⟩, step179097⟩, True.intro⟩, step179098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59204 : Forces 13 101 10 [1,5,0,0,4,0,2,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step111624
  decide +kernel

theorem step27422 : Forces 13 101 9 [1,5,0,0,4,0,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step59199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59200⟩, step59201⟩, True.intro⟩, step59202⟩, True.intro⟩, step59203⟩, True.intro⟩, step59204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59205 : Forces 13 101 10 [1,5,0,0,4,0,2,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59206 : Forces 13 101 10 [1,5,9,0,4,0,2,0,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step59207 : Forces 13 101 10 [1,5,0,9,4,0,2,0,0,8,7,3] [] Required := by
  refine priced 10000 [(143,p 0xcb2620e4c9314418834518828c2),(928,p 0xcaa520e44831439882c518828c2),(215,p 0xaa2420e3c731418c6),(143,p 0x4a52)] ?_
  decide +kernel

theorem step59208 : Forces 13 101 10 [1,5,0,0,4,9,2,0,0,8,7,3] [] Required := by
  refine collision 4 7 9 11 15 ?_
  decide +kernel

theorem step267032 : Forces 13 101 13 [1,5,0,0,4,0,2,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267033 : Forces 13 101 13 [1,5,12,0,4,0,2,9,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step356701 : Forces 13 101 14 [1,5,0,12,4,0,2,9,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356702 : Forces 13 101 14 [1,5,13,12,4,0,2,9,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356703 : Forces 13 101 14 [1,5,0,12,4,13,2,9,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356704 : Forces 13 101 14 [1,5,0,12,4,0,2,9,13,8,7,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step267034 : Forces 13 101 13 [1,5,0,12,4,0,2,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step356701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356702⟩, True.intro⟩, True.intro⟩, step356703⟩, True.intro⟩, True.intro⟩, step356704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267035 : Forces 13 101 13 [1,5,0,0,4,12,2,9,0,8,7,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step267036 : Forces 13 101 13 [1,5,0,0,4,0,2,9,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step179099 : Forces 13 101 12 [1,5,0,0,4,0,2,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step267032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267033⟩, step267034⟩, True.intro⟩, step267035⟩, True.intro⟩, True.intro⟩, step267036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111625 : Forces 13 101 11 [1,5,0,0,4,0,2,9,0,8,7,3] [] Required := by
  refine advance 6 8 ?_ step179099
  decide +kernel

theorem step59209 : Forces 13 101 10 [1,5,0,0,4,0,2,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step111625
  decide +kernel

theorem step179100 : Forces 13 101 12 [1,5,0,0,4,0,2,0,9,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179101 : Forces 13 101 12 [1,5,11,0,4,0,2,0,9,8,7,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step179102 : Forces 13 101 12 [1,5,0,11,4,0,2,0,9,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step179103 : Forces 13 101 12 [1,5,0,0,4,11,2,0,9,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step179104 : Forces 13 101 12 [1,5,0,0,4,0,2,11,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111626 : Forces 13 101 11 [1,5,0,0,4,0,2,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step179100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179101⟩, step179102⟩, True.intro⟩, step179103⟩, True.intro⟩, step179104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59210 : Forces 13 101 10 [1,5,0,0,4,0,2,0,9,8,7,3] [] Required := by
  refine advance 10 12 ?_ step111626
  decide +kernel

theorem step27423 : Forces 13 101 9 [1,5,0,0,4,0,2,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step59205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59206⟩, step59207⟩, True.intro⟩, step59208⟩, True.intro⟩, step59209⟩, step59210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12515 : Forces 13 101 8 [1,5,0,0,4,0,2,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step27417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27418⟩, step27419⟩, True.intro⟩, step27420⟩, True.intro⟩, step27421⟩, step27422⟩, step27423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5600 : Forces 13 101 7 [1,0,5,0,4,0,2,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step27424 : Forces 13 101 9 [1,6,5,0,4,0,2,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step27425 : Forces 13 101 9 [1,6,5,8,4,0,2,0,0,0,0,3] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step27426 : Forces 13 101 9 [1,6,5,0,4,8,2,0,0,0,0,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step27427 : Forces 13 101 9 [1,6,5,0,4,0,2,8,0,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x6595ca4a0524e44831458a41852082902),(1,p 0x1965525281293911cc5162106),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step59211 : Forces 13 101 10 [1,6,5,0,4,0,2,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step59212 : Forces 13 101 10 [1,6,5,9,4,0,2,0,8,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step59213 : Forces 13 101 10 [1,6,5,0,4,9,2,0,8,0,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step59214 : Forces 13 101 10 [1,6,5,0,4,0,2,9,8,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step59215 : Forces 13 101 10 [1,6,5,0,4,0,2,0,8,9,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d431692a520e44831478a41852082902),(2,p 0xc98b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step59216 : Forces 13 101 10 [1,6,5,0,4,0,2,0,8,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27428 : Forces 13 101 9 [1,6,5,0,4,0,2,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step59211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59212⟩, True.intro⟩, step59213⟩, True.intro⟩, step59214⟩, True.intro⟩, step59215⟩, step59216⟩, True.intro⟩
  decide +kernel

theorem step27429 : Forces 13 101 9 [1,6,5,0,4,0,2,0,0,8,0,3] [] Required := by
  refine priced 10001 [(1000,p 0x64c5a8caa520e44831458a41852082902),(667,p 0x19316a2a890838f1cc5162106),(333,p 0x3262d455121071e398a)] ?_
  decide +kernel

theorem step27430 : Forces 13 101 9 [1,6,5,0,4,0,2,0,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12516 : Forces 13 101 8 [1,6,5,0,4,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step27424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27425⟩, True.intro⟩, step27426⟩, True.intro⟩, step27427⟩, step27428⟩, step27429⟩, step27430⟩, True.intro⟩
  decide +kernel

theorem step5601 : Forces 13 101 7 [1,6,5,0,4,0,2,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step12516
  decide +kernel

theorem step5602 : Forces 13 101 7 [1,0,5,6,4,0,2,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step5603 : Forces 13 101 7 [1,0,5,0,4,6,2,0,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0xcb2cb2620e2d061482911c831e3882),(1,p 0x32aaa890838b10830e1882),(1,p 0x65525290e1882)] ?_
  decide +kernel

theorem step5604 : Forces 13 101 7 [1,0,5,0,4,0,2,6,0,0,0,3] [] Required := by
  refine priced 5001 [(345,p 0xcb2c96940a49c890628d1483162882),(43,p 0xcb2b94940949c890628b1483162882),(388,p 0xcb2a92940949c890628b14830e1882),(86,p 0x65525290e1882)] ?_
  decide +kernel

theorem step5605 : Forces 13 101 7 [1,0,5,0,4,0,2,0,6,0,0,3] [] Required := by
  refine priced 20 [(1,p 0xcb262925cb41c992628f1c83162882),(2,p 0xcb25a924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5606 : Forces 13 101 7 [1,0,5,0,4,0,2,0,0,6,0,3] [] Required := by
  refine priced 10002 [(222,p 0xc98b51964c41c990628f1c83162882),(334,p 0xc98b51954a41c890628b1483162882),(333,p 0xc98b51954a41c890628b1483122082),(889,p 0xc98b51544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step12517 : Forces 13 101 8 [1,0,5,0,4,0,2,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step111627 : Forces 13 101 11 [1,7,5,0,4,0,2,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111628 : Forces 13 101 11 [1,7,5,10,4,0,2,0,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step111629 : Forces 13 101 11 [1,7,5,0,4,10,2,0,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111630 : Forces 13 101 11 [1,7,5,0,4,0,2,10,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step179105 : Forces 13 101 12 [1,7,5,0,4,0,2,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179106 : Forces 13 101 12 [1,7,5,11,4,0,2,0,10,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step179107 : Forces 13 101 12 [1,7,5,0,4,11,2,0,10,0,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step179108 : Forces 13 101 12 [1,7,5,0,4,0,2,11,10,0,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step179109 : Forces 13 101 12 [1,7,5,0,4,0,2,0,10,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step111631 : Forces 13 101 11 [1,7,5,0,4,0,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step179105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179106⟩, True.intro⟩, step179107⟩, True.intro⟩, step179108⟩, True.intro⟩, step179109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179110 : Forces 13 101 12 [1,7,5,0,4,0,2,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step179111 : Forces 13 101 12 [1,7,5,11,4,0,2,0,0,10,6,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step179112 : Forces 13 101 12 [1,7,5,0,4,11,2,0,0,10,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step179113 : Forces 13 101 12 [1,7,5,0,4,0,2,11,0,10,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step179114 : Forces 13 101 12 [1,7,5,0,4,0,2,0,11,10,6,3] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step111632 : Forces 13 101 11 [1,7,5,0,4,0,2,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step179110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179111⟩, True.intro⟩, step179112⟩, True.intro⟩, step179113⟩, step179114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59217 : Forces 13 101 10 [1,7,5,0,4,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step111627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111628⟩, True.intro⟩, step111629⟩, True.intro⟩, step111630⟩, step111631⟩, step111632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27431 : Forces 13 101 9 [1,7,5,0,4,0,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59217
  decide +kernel

theorem step12518 : Forces 13 101 8 [1,7,5,0,4,0,2,0,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step27431
  decide +kernel

theorem step12519 : Forces 13 101 8 [1,0,5,7,4,0,2,0,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step12520 : Forces 13 101 8 [1,0,5,0,4,7,2,0,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12521 : Forces 13 101 8 [1,0,5,0,4,0,2,7,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step27432 : Forces 13 101 9 [1,0,5,0,4,0,2,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step27433 : Forces 13 101 9 [1,8,5,0,4,0,2,0,7,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step27434 : Forces 13 101 9 [1,0,5,8,4,0,2,0,7,0,6,3] [] Required := by
  refine priced 102 [(3,p 0x19314932620e4c931441881cc3162882),(2,p 0xc98a499310722398a1cc4162882),(7,p 0xc98a493250722398a1cc4122082)] ?_
  decide +kernel

theorem step27435 : Forces 13 101 9 [1,0,5,0,4,8,2,0,7,0,6,3] [] Required := by
  refine priced 80 [(2,p 0x19314932620e290612828f1c83162882),(3,p 0x1931492a520e250612828f1c83162882),(5,p 0x64c524992838b14830e1882),(10,p 0xa1082)] ?_
  decide +kernel

theorem step27436 : Forces 13 101 9 [1,0,5,0,4,0,2,8,7,0,6,3] [] Required := by
  refine priced 10001 [(169,p 0x19314918a40c51cc96629320831e3882),(594,p 0x19314918a40c51c992628f1483162882),(1610,p 0xa1082)] ?_
  decide +kernel

theorem step27437 : Forces 13 101 9 [1,0,5,0,4,0,2,0,7,8,6,3] [] Required := by
  refine priced 10000 [(114,p 0x64c41c990628f1883162882),(454,p 0x64c41c890628f1883162882),(341,p 0x4c841c78e628b14830e1882),(682,p 0x44841c78e628b10830e1882),(341,p 0x44841c398c10840e1882)] ?_
  decide +kernel

theorem step12522 : Forces 13 101 8 [1,0,5,0,4,0,2,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step27432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27433⟩, True.intro⟩, step27434⟩, True.intro⟩, step27435⟩, True.intro⟩, step27436⟩, True.intro⟩, step27437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27438 : Forces 13 101 9 [1,0,5,0,4,0,2,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step27439 : Forces 13 101 9 [1,8,5,0,4,0,2,0,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step27440 : Forces 13 101 9 [1,0,5,8,4,0,2,0,0,7,6,3] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step27441 : Forces 13 101 9 [1,0,5,0,4,8,2,0,0,7,6,3] [] Required := by
  refine priced 10000 [(114,p 0xcb2620e250610828f1883162882),(454,p 0xcb2620e210610828f1883162882),(341,p 0x2e990838b14830e1882),(682,p 0x2a890838b10830e1882),(341,p 0x9a2420e10840e1882)] ?_
  decide +kernel

theorem step27442 : Forces 13 101 9 [1,0,5,0,4,0,2,8,0,7,6,3] [] Required := by
  refine priced 9999 [(645,p 0xc98940c49c990628f1c83162882),(323,p 0xa92940949c88e628b14830e1882),(322,p 0x94a478e628b10830e1882),(1129,p 0xa1082)] ?_
  decide +kernel

theorem step27443 : Forces 13 101 9 [1,0,5,0,4,0,2,0,8,7,6,3] [] Required := by
  refine priced 10000 [(114,p 0x64c41c990628f1883162882),(454,p 0x64c41c890628f1883162882),(341,p 0x4c841c78e628b14830e1882),(682,p 0x44841c78e628b10830e1882),(341,p 0x44841c398c10840e1882)] ?_
  decide +kernel

theorem step12523 : Forces 13 101 8 [1,0,5,0,4,0,2,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step27438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27439⟩, True.intro⟩, step27440⟩, True.intro⟩, step27441⟩, True.intro⟩, step27442⟩, step27443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5607 : Forces 13 101 7 [1,0,5,0,4,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step12517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12518⟩, True.intro⟩, step12519⟩, True.intro⟩, step12520⟩, True.intro⟩, step12521⟩, step12522⟩, step12523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2128 : Forces 13 101 6 [1,0,5,0,4,0,2,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step5600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5601⟩, True.intro⟩, step5602⟩, True.intro⟩, step5603⟩, True.intro⟩, step5604⟩, step5605⟩, step5606⟩, step5607⟩, True.intro⟩
  decide +kernel

theorem step2129 : Forces 13 101 6 [1,0,0,5,4,0,2,0,0,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x1965964a41c89062883106962882),(66,p 0x1965964941c89062883105962882),(263,p 0x1965964941c89062873105962882),(66,p 0x1965954941c89062873105962882),(197,p 0x1965954941c88e62873105962882),(197,p 0x196594c941c88e62873105922082),(724,p 0x32aa6421018c60a1082)] ?_
  decide +kernel

theorem step2130 : Forces 13 101 6 [1,0,0,0,4,5,2,0,0,0,0,3] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

theorem step2131 : Forces 13 101 6 [1,0,0,0,4,0,2,5,0,0,0,3] [] Required := by
  refine priced 9998 [(238,p 0x19659312818939324c52289e3882),(476,p 0x19659312818939324c5226962882),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

theorem step5608 : Forces 13 101 7 [1,0,0,0,4,0,2,0,5,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step27444 : Forces 13 101 9 [1,6,0,0,4,0,2,0,5,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27445 : Forces 13 101 9 [1,6,8,0,4,0,2,0,5,0,0,3] [] Required := by
  refine priced 13 [(1,p 0x65931492a520e4c831478a41852082902),(1,p 0x1964b524992838f1cc5162106)] ?_
  decide +kernel

theorem step27446 : Forces 13 101 9 [1,6,0,8,4,0,2,0,5,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step27447 : Forces 13 101 9 [1,6,0,0,4,8,2,0,5,0,0,3] [] Required := by
  refine priced 10007 [(556,p 0x659314932620e29061282913c718838c2),(555,p 0x195ca52489083891c318818c2),(1111,p 0x2e5294),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step27448 : Forces 13 101 9 [1,6,0,0,4,0,2,8,5,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step27449 : Forces 13 101 9 [1,6,0,0,4,0,2,0,5,8,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59218 : Forces 13 101 10 [1,6,0,0,4,0,2,0,5,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111633 : Forces 13 101 11 [1,6,9,0,4,0,2,0,5,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111634 : Forces 13 101 11 [1,6,9,10,4,0,2,0,5,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x32629264c41c99062873103986),(555,p 0x193149264a0e4473143988)] ?_
  decide +kernel

theorem step111635 : Forces 13 101 11 [1,6,9,0,4,10,2,0,5,0,8,3] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step111636 : Forces 13 101 11 [1,6,9,0,4,0,2,10,5,0,8,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step111637 : Forces 13 101 11 [1,6,9,0,4,0,2,0,5,10,8,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step59219 : Forces 13 101 10 [1,6,9,0,4,0,2,0,5,0,8,3] [] Required := by
  refine splitGap ?_ step111633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111634⟩, True.intro⟩, step111635⟩, True.intro⟩, step111636⟩, True.intro⟩, step111637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59220 : Forces 13 101 10 [1,6,0,9,4,0,2,0,5,0,8,3] [] Required := by
  refine priced 9996 [(121,p 0x19314932620e64a31449883c718838c2),(303,p 0x1931492e5a0e4c831439882c518828c2),(606,p 0x1931492a520e44731439882c518828c2),(182,p 0xa528398c)] ?_
  decide +kernel

theorem step59221 : Forces 13 101 10 [1,6,0,0,4,9,2,0,5,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59222 : Forces 13 101 10 [1,6,0,0,4,0,2,9,5,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59223 : Forces 13 101 10 [1,6,0,0,4,0,2,0,5,9,8,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27450 : Forces 13 101 9 [1,6,0,0,4,0,2,0,5,0,8,3] [] Required := by
  refine splitGap ?_ step59218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59219⟩, step59220⟩, True.intro⟩, step59221⟩, True.intro⟩, step59222⟩, True.intro⟩, step59223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12524 : Forces 13 101 8 [1,6,0,0,4,0,2,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step27444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27445⟩, step27446⟩, True.intro⟩, step27447⟩, True.intro⟩, step27448⟩, True.intro⟩, step27449⟩, step27450⟩, True.intro⟩
  decide +kernel

theorem step5609 : Forces 13 101 7 [1,6,0,0,4,0,2,0,5,0,0,3] [] Required := by
  refine advance 0 2 ?_ step12524
  decide +kernel

theorem step5610 : Forces 13 101 7 [1,0,6,0,4,0,2,0,5,0,0,3] [] Required := by
  refine priced 20 [(1,p 0xcb262925cb41c992628f1c83162882),(2,p 0xcb25a924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5611 : Forces 13 101 7 [1,0,0,6,4,0,2,0,5,0,0,3] [] Required := by
  refine priced 10004 [(755,p 0xcb2629264b41c99062873107962882),(236,p 0xcb262924c941c78e62873105922082),(47,p 0xcb262923c731438a1082)] ?_
  decide +kernel

theorem step5612 : Forces 13 101 7 [1,0,0,0,4,6,2,0,5,0,0,3] [] Required := by
  refine priced 9999 [(385,p 0xcb2629264c41c620c31052679e3882),(68,p 0xcb2629254941c4a0c25051e79e3882),(304,p 0x32c98a49321071e38e1882),(764,p 0x19294a1238e1882)] ?_
  decide +kernel

theorem step5613 : Forces 13 101 7 [1,0,0,0,4,0,2,6,5,0,0,3] [] Required := by
  refine priced 10004 [(99,p 0xcb26292314818a39930c52679a3082),(131,p 0xcb26292314818a39324c51e5962882),(592,p 0x659314918a41320c51e5962882),(132,p 0x659314918a41320c51a5962882),(132,p 0xc94a50631838e1882),(625,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5614 : Forces 13 101 7 [1,0,0,0,4,0,2,0,5,6,0,3] [] Required := by
  refine priced 10002 [(381,p 0xc98b50c5a4c98839528c51e7962882),(238,p 0xc98b50c5a4a94838f1cc51e5962882),(79,p 0xc98b50c5a4a94838f1cc51658e1882),(635,p 0xc98b50c5a4990838f1cc51658e1882),(96,p 0x3262d42d6910840f1cc51638a1082)] ?_
  decide +kernel

theorem step12525 : Forces 13 101 8 [1,0,0,0,4,0,2,0,5,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step111638 : Forces 13 101 11 [1,7,0,0,4,0,2,0,5,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179115 : Forces 13 101 12 [1,7,10,0,4,0,2,0,5,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179116 : Forces 13 101 12 [1,7,10,11,4,0,2,0,5,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step179117 : Forces 13 101 12 [1,7,10,0,4,11,2,0,5,0,6,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step179118 : Forces 13 101 12 [1,7,10,0,4,0,2,11,5,0,6,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step179119 : Forces 13 101 12 [1,7,10,0,4,0,2,0,5,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step111639 : Forces 13 101 11 [1,7,10,0,4,0,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step179115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179116⟩, True.intro⟩, step179117⟩, True.intro⟩, step179118⟩, True.intro⟩, step179119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111640 : Forces 13 101 11 [1,7,0,10,4,0,2,0,5,0,6,3] [] Required := by
  refine priced 9999 [(117,p 0x19314932620e4c831439882c518828c2),(156,p 0x1931492e520e4c831439882c518828c2),(508,p 0x1931492a520e4c831439882c518828c2),(156,p 0x1931492a520e44731439882c518828c2),(313,p 0x193149264a0e3c731439882c318818c2)] ?_
  decide +kernel

theorem step179120 : Forces 13 101 12 [1,7,0,0,4,10,2,0,5,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356705 : Forces 13 101 14 [1,7,11,0,4,10,2,0,5,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356706 : Forces 13 101 14 [1,7,11,13,4,10,2,0,5,0,6,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356707 : Forces 13 101 14 [1,7,11,0,4,10,2,13,5,0,6,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step356708 : Forces 13 101 14 [1,7,11,0,4,10,2,0,5,13,6,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step267037 : Forces 13 101 13 [1,7,11,0,4,10,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step356705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356707⟩, True.intro⟩, step356708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179121 : Forces 13 101 12 [1,7,11,0,4,10,2,0,5,0,6,3] [] Required := by
  refine advance 5 7 ?_ step267037
  decide +kernel

theorem step179122 : Forces 13 101 12 [1,7,0,11,4,10,2,0,5,0,6,3] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x64c5249928388418420a2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step179123 : Forces 13 101 12 [1,7,0,0,4,10,2,11,5,0,6,3] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step179124 : Forces 13 101 12 [1,7,0,0,4,10,2,0,5,11,6,3] [] Required := by
  refine collision 4 7 8 10 16 ?_
  decide +kernel

theorem step111641 : Forces 13 101 11 [1,7,0,0,4,10,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step179120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179121⟩, step179122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179123⟩, True.intro⟩, step179124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111642 : Forces 13 101 11 [1,7,0,0,4,0,2,10,5,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step111643 : Forces 13 101 11 [1,7,0,0,4,0,2,0,5,10,6,3] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59224 : Forces 13 101 10 [1,7,0,0,4,0,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step111638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111639⟩, step111640⟩, True.intro⟩, step111641⟩, True.intro⟩, step111642⟩, True.intro⟩, step111643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27451 : Forces 13 101 9 [1,7,0,0,4,0,2,0,5,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59224
  decide +kernel

theorem step12526 : Forces 13 101 8 [1,7,0,0,4,0,2,0,5,0,6,3] [] Required := by
  refine advance 0 2 ?_ step27451
  decide +kernel

theorem step12527 : Forces 13 101 8 [1,0,7,0,4,0,2,0,5,0,6,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step12528 : Forces 13 101 8 [1,0,0,7,4,0,2,0,5,0,6,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step12529 : Forces 13 101 8 [1,0,0,0,4,7,2,0,5,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12530 : Forces 13 101 8 [1,0,0,0,4,0,2,7,5,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12531 : Forces 13 101 8 [1,0,0,0,4,0,2,0,5,7,6,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5615 : Forces 13 101 7 [1,0,0,0,4,0,2,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step12525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12526⟩, step12527⟩, step12528⟩, True.intro⟩, step12529⟩, True.intro⟩, step12530⟩, True.intro⟩, step12531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2132 : Forces 13 101 6 [1,0,0,0,4,0,2,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step5608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5609⟩, step5610⟩, step5611⟩, True.intro⟩, step5612⟩, True.intro⟩, step5613⟩, True.intro⟩, step5614⟩, step5615⟩, True.intro⟩
  decide +kernel

end Pure13L101
