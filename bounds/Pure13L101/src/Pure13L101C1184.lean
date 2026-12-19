import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77167 : Forces 13 101 10 [1,7,0,0,3,0,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step137302 : Forces 13 101 11 [1,7,9,0,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step137303 : Forces 13 101 11 [1,7,9,10,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step213871 : Forces 13 101 12 [1,7,9,0,3,10,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step213872 : Forces 13 101 12 [1,7,9,11,3,10,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step213873 : Forces 13 101 12 [1,7,9,0,3,10,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step306431 : Forces 13 101 13 [1,7,9,0,3,10,5,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306432 : Forces 13 101 13 [1,7,9,12,3,10,5,0,11,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step306433 : Forces 13 101 13 [1,7,9,0,3,10,5,12,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step306434 : Forces 13 101 13 [1,7,9,0,3,10,5,0,11,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step213874 : Forces 13 101 12 [1,7,9,0,3,10,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step306431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306433⟩, True.intro⟩, step306434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213875 : Forces 13 101 12 [1,7,9,0,3,10,5,0,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137304 : Forces 13 101 11 [1,7,9,0,3,10,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step213871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213873⟩, step213874⟩, step213875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213876 : Forces 13 101 12 [1,7,9,0,3,0,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213877 : Forces 13 101 12 [1,7,9,11,3,0,5,10,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step213878 : Forces 13 101 12 [1,7,9,0,3,11,5,10,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step306435 : Forces 13 101 13 [1,7,9,0,3,0,5,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306436 : Forces 13 101 13 [1,7,9,12,3,0,5,10,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step306437 : Forces 13 101 13 [1,7,9,0,3,12,5,10,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306438 : Forces 13 101 13 [1,7,9,0,3,0,5,10,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step213879 : Forces 13 101 12 [1,7,9,0,3,0,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step306435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306436⟩, True.intro⟩, step306437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213880 : Forces 13 101 12 [1,7,9,0,3,0,5,10,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137305 : Forces 13 101 11 [1,7,9,0,3,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step213876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213877⟩, True.intro⟩, step213878⟩, True.intro⟩, True.intro⟩, step213879⟩, step213880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213881 : Forces 13 101 12 [1,7,9,0,3,0,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213882 : Forces 13 101 12 [1,7,9,11,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step213883 : Forces 13 101 12 [1,7,9,0,3,11,5,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step213884 : Forces 13 101 12 [1,7,9,0,3,0,5,11,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step213885 : Forces 13 101 12 [1,7,9,0,3,0,5,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137306 : Forces 13 101 11 [1,7,9,0,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213882⟩, True.intro⟩, step213883⟩, True.intro⟩, step213884⟩, True.intro⟩, step213885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137307 : Forces 13 101 11 [1,7,9,0,3,0,5,0,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step77168 : Forces 13 101 10 [1,7,9,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137303⟩, True.intro⟩, step137304⟩, True.intro⟩, step137305⟩, step137306⟩, step137307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137308 : Forces 13 101 11 [1,7,0,9,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step137309 : Forces 13 101 11 [1,7,10,9,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step213886 : Forces 13 101 12 [1,7,0,9,3,10,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step213887 : Forces 13 101 12 [1,7,11,9,3,10,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step213888 : Forces 13 101 12 [1,7,0,9,3,10,5,11,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x65931281893894984a4a3c618830c2),(2,p 0xca64a501c318818c2),(1,p 0x6494a418c6)] ?_
  decide +kernel

theorem step419523 : Forces 13 101 15 [1,7,0,9,3,10,5,0,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419524 : Forces 13 101 15 [1,7,14,9,3,10,5,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step419525 : Forces 13 101 15 [1,7,0,9,3,10,5,14,11,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a48c520628e3c718838c2),(2000,p 0x5294)] ?_
  decide +kernel

theorem step419526 : Forces 13 101 15 [1,7,0,9,3,10,5,0,11,14,4,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step379157 : Forces 13 101 14 [1,7,0,9,3,10,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step419523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419525⟩, True.intro⟩, step419526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306439 : Forces 13 101 13 [1,7,0,9,3,10,5,0,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379157
  decide +kernel

theorem step213889 : Forces 13 101 12 [1,7,0,9,3,10,5,0,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306439
  decide +kernel

theorem step213890 : Forces 13 101 12 [1,7,0,9,3,10,5,0,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137310 : Forces 13 101 11 [1,7,0,9,3,10,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step213886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213888⟩, step213889⟩, step213890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213891 : Forces 13 101 12 [1,7,0,9,3,0,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step213892 : Forces 13 101 12 [1,7,11,9,3,0,5,10,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step213893 : Forces 13 101 12 [1,7,0,9,3,11,5,10,0,0,4,2] [] Required := by
  refine priced 10004 [(541,p 0x65931281893894984a4a3c618830c2),(270,p 0x1964a4a04a4e2c518828c2),(540,p 0x6494a418c6)] ?_
  decide +kernel

theorem step379158 : Forces 13 101 14 [1,7,0,9,3,0,5,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step379159 : Forces 13 101 14 [1,7,13,9,3,0,5,10,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step379160 : Forces 13 101 14 [1,7,0,9,3,13,5,10,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step419527 : Forces 13 101 15 [1,7,0,9,3,0,5,10,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419528 : Forces 13 101 15 [1,7,14,9,3,0,5,10,11,13,4,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step419529 : Forces 13 101 15 [1,7,0,9,3,14,5,10,11,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step379161 : Forces 13 101 14 [1,7,0,9,3,0,5,10,11,13,4,2] [] Required := by
  refine splitGap ?_ step419527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419528⟩, True.intro⟩, True.intro⟩, step419529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306440 : Forces 13 101 13 [1,7,0,9,3,0,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step379158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379159⟩, True.intro⟩, True.intro⟩, step379160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213894 : Forces 13 101 12 [1,7,0,9,3,0,5,10,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306440
  decide +kernel

theorem step213895 : Forces 13 101 12 [1,7,0,9,3,0,5,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step137311 : Forces 13 101 11 [1,7,0,9,3,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step213891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213892⟩, True.intro⟩, True.intro⟩, step213893⟩, True.intro⟩, True.intro⟩, step213894⟩, step213895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213896 : Forces 13 101 12 [1,7,0,9,3,0,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213897 : Forces 13 101 12 [1,7,11,9,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step379162 : Forces 13 101 14 [1,7,0,9,3,11,5,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379163 : Forces 13 101 14 [1,7,13,9,3,11,5,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379164 : Forces 13 101 14 [1,7,0,9,3,11,5,13,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step379165 : Forces 13 101 14 [1,7,0,9,3,11,5,0,10,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step306441 : Forces 13 101 13 [1,7,0,9,3,11,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step379162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379164⟩, True.intro⟩, step379165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213898 : Forces 13 101 12 [1,7,0,9,3,11,5,0,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306441
  decide +kernel

theorem step379166 : Forces 13 101 14 [1,7,0,9,3,0,5,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step379167 : Forces 13 101 14 [1,7,13,9,3,0,5,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step379168 : Forces 13 101 14 [1,7,0,9,3,13,5,11,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step419530 : Forces 13 101 15 [1,7,0,9,3,0,5,11,10,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419531 : Forces 13 101 15 [1,7,14,9,3,0,5,11,10,13,4,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step419532 : Forces 13 101 15 [1,7,0,9,3,14,5,11,10,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step379169 : Forces 13 101 14 [1,7,0,9,3,0,5,11,10,13,4,2] [] Required := by
  refine splitGap ?_ step419530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419531⟩, True.intro⟩, True.intro⟩, step419532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306442 : Forces 13 101 13 [1,7,0,9,3,0,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step379166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379167⟩, True.intro⟩, True.intro⟩, step379168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213899 : Forces 13 101 12 [1,7,0,9,3,0,5,11,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306442
  decide +kernel

theorem step379170 : Forces 13 101 14 [1,7,0,9,3,0,5,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379171 : Forces 13 101 14 [1,7,13,9,3,0,5,0,10,11,4,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step379172 : Forces 13 101 14 [1,7,0,9,3,13,5,0,10,11,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step419533 : Forces 13 101 15 [1,7,0,9,3,0,5,13,10,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419534 : Forces 13 101 15 [1,7,14,9,3,0,5,13,10,11,4,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step419535 : Forces 13 101 15 [1,7,0,9,3,14,5,13,10,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379173 : Forces 13 101 14 [1,7,0,9,3,0,5,13,10,11,4,2] [] Required := by
  refine splitGap ?_ step419533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419534⟩, True.intro⟩, True.intro⟩, step419535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306443 : Forces 13 101 13 [1,7,0,9,3,0,5,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step379170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379171⟩, True.intro⟩, True.intro⟩, step379172⟩, True.intro⟩, step379173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213900 : Forces 13 101 12 [1,7,0,9,3,0,5,0,10,11,4,2] [] Required := by
  refine advance 3 5 ?_ step306443
  decide +kernel

theorem step137312 : Forces 13 101 11 [1,7,0,9,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213897⟩, True.intro⟩, True.intro⟩, step213898⟩, True.intro⟩, step213899⟩, True.intro⟩, step213900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213901 : Forces 13 101 12 [1,7,0,9,3,0,5,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213902 : Forces 13 101 12 [1,7,11,9,3,0,5,0,0,10,4,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step213903 : Forces 13 101 12 [1,7,0,9,3,11,5,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step213904 : Forces 13 101 12 [1,7,0,9,3,0,5,11,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step379174 : Forces 13 101 14 [1,7,0,9,3,0,5,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379175 : Forces 13 101 14 [1,7,13,9,3,0,5,0,11,10,4,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step379176 : Forces 13 101 14 [1,7,0,9,3,13,5,0,11,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step439082 : Forces 13 101 16 [1,7,0,9,3,0,5,13,11,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439083 : Forces 13 101 16 [1,7,15,9,3,0,5,13,11,10,4,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step439084 : Forces 13 101 16 [1,7,0,9,3,15,5,13,11,10,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step419536 : Forces 13 101 15 [1,7,0,9,3,0,5,13,11,10,4,2] [] Required := by
  refine splitGap ?_ step439082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439083⟩, True.intro⟩, True.intro⟩, step439084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379177 : Forces 13 101 14 [1,7,0,9,3,0,5,13,11,10,4,2] [] Required := by
  refine advance 9 11 ?_ step419536
  decide +kernel

theorem step306444 : Forces 13 101 13 [1,7,0,9,3,0,5,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step379174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379175⟩, True.intro⟩, True.intro⟩, step379176⟩, True.intro⟩, step379177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213905 : Forces 13 101 12 [1,7,0,9,3,0,5,0,11,10,4,2] [] Required := by
  refine advance 3 5 ?_ step306444
  decide +kernel

theorem step137313 : Forces 13 101 11 [1,7,0,9,3,0,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step213901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213902⟩, True.intro⟩, True.intro⟩, step213903⟩, True.intro⟩, step213904⟩, step213905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77169 : Forces 13 101 10 [1,7,0,9,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137309⟩, True.intro⟩, True.intro⟩, step137310⟩, True.intro⟩, step137311⟩, step137312⟩, step137313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137314 : Forces 13 101 11 [1,7,0,0,3,9,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step137315 : Forces 13 101 11 [1,7,10,0,3,9,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step137316 : Forces 13 101 11 [1,7,0,10,3,9,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step213906 : Forces 13 101 12 [1,7,0,0,3,9,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step213907 : Forces 13 101 12 [1,7,11,0,3,9,5,10,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step213908 : Forces 13 101 12 [1,7,0,11,3,9,5,10,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step379178 : Forces 13 101 14 [1,7,0,0,3,9,5,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379179 : Forces 13 101 14 [1,7,13,0,3,9,5,10,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step379180 : Forces 13 101 14 [1,7,0,13,3,9,5,10,11,0,4,2] [] Required := by
  refine priced 2 [(2,p 0xa52818c6)] ?_
  decide +kernel

theorem step379181 : Forces 13 101 14 [1,7,0,0,3,9,5,10,11,13,4,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step306445 : Forces 13 101 13 [1,7,0,0,3,9,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step379178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379179⟩, step379180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213909 : Forces 13 101 12 [1,7,0,0,3,9,5,10,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306445
  decide +kernel

theorem step213910 : Forces 13 101 12 [1,7,0,0,3,9,5,10,0,11,4,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step137317 : Forces 13 101 11 [1,7,0,0,3,9,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step213906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213907⟩, step213908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213909⟩, step213910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213911 : Forces 13 101 12 [1,7,0,0,3,9,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379182 : Forces 13 101 14 [1,7,11,0,3,9,5,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379183 : Forces 13 101 14 [1,7,11,13,3,9,5,0,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step379184 : Forces 13 101 14 [1,7,11,0,3,9,5,13,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step379185 : Forces 13 101 14 [1,7,11,0,3,9,5,0,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306446 : Forces 13 101 13 [1,7,11,0,3,9,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step379182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379184⟩, True.intro⟩, step379185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213912 : Forces 13 101 12 [1,7,11,0,3,9,5,0,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306446
  decide +kernel

theorem step213913 : Forces 13 101 12 [1,7,0,11,3,9,5,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step379186 : Forces 13 101 14 [1,7,0,0,3,9,5,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379187 : Forces 13 101 14 [1,7,13,0,3,9,5,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step379188 : Forces 13 101 14 [1,7,0,13,3,9,5,11,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step379189 : Forces 13 101 14 [1,7,0,0,3,9,5,11,10,13,4,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step306447 : Forces 13 101 13 [1,7,0,0,3,9,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step379186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379187⟩, step379188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213914 : Forces 13 101 12 [1,7,0,0,3,9,5,11,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306447
  decide +kernel

theorem step213915 : Forces 13 101 12 [1,7,0,0,3,9,5,0,10,11,4,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step137318 : Forces 13 101 11 [1,7,0,0,3,9,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213912⟩, step213913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213914⟩, True.intro⟩, step213915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137319 : Forces 13 101 11 [1,7,0,0,3,9,5,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step77170 : Forces 13 101 10 [1,7,0,0,3,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137315⟩, step137316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137317⟩, step137318⟩, step137319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137320 : Forces 13 101 11 [1,7,0,0,3,0,5,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213916 : Forces 13 101 12 [1,7,10,0,3,0,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213917 : Forces 13 101 12 [1,7,10,11,3,0,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213918 : Forces 13 101 12 [1,7,10,0,3,11,5,9,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step306448 : Forces 13 101 13 [1,7,10,0,3,0,5,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306449 : Forces 13 101 13 [1,7,10,12,3,0,5,9,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step306450 : Forces 13 101 13 [1,7,10,0,3,12,5,9,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step306451 : Forces 13 101 13 [1,7,10,0,3,0,5,9,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step213919 : Forces 13 101 12 [1,7,10,0,3,0,5,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step306448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306449⟩, True.intro⟩, step306450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213920 : Forces 13 101 12 [1,7,10,0,3,0,5,9,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137321 : Forces 13 101 11 [1,7,10,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step213916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213917⟩, True.intro⟩, step213918⟩, True.intro⟩, True.intro⟩, step213919⟩, step213920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213921 : Forces 13 101 12 [1,7,0,10,3,0,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step306452 : Forces 13 101 13 [1,7,11,10,3,0,5,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step306453 : Forces 13 101 13 [1,7,11,10,3,12,5,9,0,0,4,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step306454 : Forces 13 101 13 [1,7,11,10,3,0,5,9,12,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step306455 : Forces 13 101 13 [1,7,11,10,3,0,5,9,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step213922 : Forces 13 101 12 [1,7,11,10,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step306452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306453⟩, True.intro⟩, True.intro⟩, step306454⟩, step306455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213923 : Forces 13 101 12 [1,7,0,10,3,11,5,9,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step306456 : Forces 13 101 13 [1,7,0,10,3,0,5,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306457 : Forces 13 101 13 [1,7,12,10,3,0,5,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step306458 : Forces 13 101 13 [1,7,0,10,3,12,5,9,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step306459 : Forces 13 101 13 [1,7,0,10,3,0,5,9,11,12,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213924 : Forces 13 101 12 [1,7,0,10,3,0,5,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step306456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306457⟩, True.intro⟩, True.intro⟩, step306458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306460 : Forces 13 101 13 [1,7,0,10,3,0,5,9,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step446989 : Forces 13 101 17 [1,7,12,10,3,0,5,9,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446990 : Forces 13 101 17 [1,7,12,10,3,16,5,9,0,11,4,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step446991 : Forces 13 101 17 [1,7,12,10,3,0,5,9,16,11,4,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step439085 : Forces 13 101 16 [1,7,12,10,3,0,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step446989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446990⟩, True.intro⟩, True.intro⟩, step446991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419537 : Forces 13 101 15 [1,7,12,10,3,0,5,9,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439085
  decide +kernel

theorem step379190 : Forces 13 101 14 [1,7,12,10,3,0,5,9,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step419537
  decide +kernel

theorem step306461 : Forces 13 101 13 [1,7,12,10,3,0,5,9,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step379190
  decide +kernel

theorem step306462 : Forces 13 101 13 [1,7,0,10,3,12,5,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step306463 : Forces 13 101 13 [1,7,0,10,3,0,5,9,12,11,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213925 : Forces 13 101 12 [1,7,0,10,3,0,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step306460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306461⟩, True.intro⟩, True.intro⟩, step306462⟩, True.intro⟩, True.intro⟩, step306463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137322 : Forces 13 101 11 [1,7,0,10,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step213921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213922⟩, True.intro⟩, True.intro⟩, step213923⟩, True.intro⟩, True.intro⟩, step213924⟩, step213925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213926 : Forces 13 101 12 [1,7,0,0,3,10,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step213927 : Forces 13 101 12 [1,7,11,0,3,10,5,9,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step213928 : Forces 13 101 12 [1,7,0,11,3,10,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step306464 : Forces 13 101 13 [1,7,0,0,3,10,5,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306465 : Forces 13 101 13 [1,7,12,0,3,10,5,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step306466 : Forces 13 101 13 [1,7,0,12,3,10,5,9,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306467 : Forces 13 101 13 [1,7,0,0,3,10,5,9,11,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step213929 : Forces 13 101 12 [1,7,0,0,3,10,5,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step306464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306465⟩, step306466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213930 : Forces 13 101 12 [1,7,0,0,3,10,5,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137323 : Forces 13 101 11 [1,7,0,0,3,10,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step213926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213927⟩, step213928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213929⟩, step213930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213931 : Forces 13 101 12 [1,7,0,0,3,0,5,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step213932 : Forces 13 101 12 [1,7,11,0,3,0,5,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step213933 : Forces 13 101 12 [1,7,0,11,3,0,5,9,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213934 : Forces 13 101 12 [1,7,0,0,3,11,5,9,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step213935 : Forces 13 101 12 [1,7,0,0,3,0,5,9,10,11,4,2] [] Required := by
  refine priced 10001 [(909,p 0x990628f2c518828c2),(455,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step137324 : Forces 13 101 11 [1,7,0,0,3,0,5,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step213931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213932⟩, step213933⟩, True.intro⟩, step213934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137325 : Forces 13 101 11 [1,7,0,0,3,0,5,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step77171 : Forces 13 101 10 [1,7,0,0,3,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step137320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137321⟩, step137322⟩, True.intro⟩, step137323⟩, True.intro⟩, True.intro⟩, step137324⟩, step137325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137326 : Forces 13 101 11 [1,7,0,0,3,0,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213936 : Forces 13 101 12 [1,7,10,0,3,0,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step306468 : Forces 13 101 13 [1,7,10,11,3,0,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306469 : Forces 13 101 13 [1,7,10,11,3,12,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step306470 : Forces 13 101 13 [1,7,10,11,3,0,5,12,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step306471 : Forces 13 101 13 [1,7,10,11,3,0,5,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step213937 : Forces 13 101 12 [1,7,10,11,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step306468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306469⟩, True.intro⟩, step306470⟩, True.intro⟩, step306471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306472 : Forces 13 101 13 [1,7,10,0,3,11,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306473 : Forces 13 101 13 [1,7,10,12,3,11,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306474 : Forces 13 101 13 [1,7,10,0,3,11,5,12,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step306475 : Forces 13 101 13 [1,7,10,0,3,11,5,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step213938 : Forces 13 101 12 [1,7,10,0,3,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step306472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306474⟩, True.intro⟩, step306475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306476 : Forces 13 101 13 [1,7,10,0,3,0,5,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306477 : Forces 13 101 13 [1,7,10,12,3,0,5,11,9,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step306478 : Forces 13 101 13 [1,7,10,0,3,12,5,11,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step306479 : Forces 13 101 13 [1,7,10,0,3,0,5,11,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step213939 : Forces 13 101 12 [1,7,10,0,3,0,5,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step306476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306477⟩, True.intro⟩, step306478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213940 : Forces 13 101 12 [1,7,10,0,3,0,5,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137327 : Forces 13 101 11 [1,7,10,0,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step213936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213937⟩, True.intro⟩, step213938⟩, True.intro⟩, step213939⟩, True.intro⟩, step213940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213941 : Forces 13 101 12 [1,7,0,10,3,0,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306480 : Forces 13 101 13 [1,7,11,10,3,0,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306481 : Forces 13 101 13 [1,7,11,10,3,12,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306482 : Forces 13 101 13 [1,7,11,10,3,0,5,12,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step306483 : Forces 13 101 13 [1,7,11,10,3,0,5,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step213942 : Forces 13 101 12 [1,7,11,10,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step306480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306481⟩, True.intro⟩, step306482⟩, True.intro⟩, step306483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306484 : Forces 13 101 13 [1,7,0,10,3,11,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306485 : Forces 13 101 13 [1,7,12,10,3,11,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step306486 : Forces 13 101 13 [1,7,0,10,3,11,5,12,9,0,4,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e3c618830c2),(237,p 0xc98a48c520628e34518828c2),(207,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step306487 : Forces 13 101 13 [1,7,0,10,3,11,5,0,9,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step213943 : Forces 13 101 12 [1,7,0,10,3,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step306484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306486⟩, True.intro⟩, step306487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306488 : Forces 13 101 13 [1,7,0,10,3,0,5,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306489 : Forces 13 101 13 [1,7,12,10,3,0,5,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step306490 : Forces 13 101 13 [1,7,0,10,3,12,5,11,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step306491 : Forces 13 101 13 [1,7,0,10,3,0,5,11,9,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step213944 : Forces 13 101 12 [1,7,0,10,3,0,5,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step306488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306489⟩, True.intro⟩, True.intro⟩, step306490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306492 : Forces 13 101 13 [1,7,0,10,3,0,5,0,9,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306493 : Forces 13 101 13 [1,7,12,10,3,0,5,0,9,11,4,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step306494 : Forces 13 101 13 [1,7,0,10,3,12,5,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step306495 : Forces 13 101 13 [1,7,0,10,3,0,5,12,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step213945 : Forces 13 101 12 [1,7,0,10,3,0,5,0,9,11,4,2] [] Required := by
  refine splitGap ?_ step306492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306493⟩, True.intro⟩, True.intro⟩, step306494⟩, True.intro⟩, step306495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137328 : Forces 13 101 11 [1,7,0,10,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step213941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213942⟩, True.intro⟩, True.intro⟩, step213943⟩, True.intro⟩, step213944⟩, True.intro⟩, step213945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213946 : Forces 13 101 12 [1,7,0,0,3,10,5,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step213947 : Forces 13 101 12 [1,7,11,0,3,10,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step306496 : Forces 13 101 13 [1,7,0,11,3,10,5,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306497 : Forces 13 101 13 [1,7,12,11,3,10,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step306498 : Forces 13 101 13 [1,7,0,11,3,10,5,12,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520528e3c518828c2),(1,p 0x3262922c318818c2)] ?_
  decide +kernel

theorem step306499 : Forces 13 101 13 [1,7,0,11,3,10,5,0,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step213948 : Forces 13 101 12 [1,7,0,11,3,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step306496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306498⟩, True.intro⟩, step306499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306500 : Forces 13 101 13 [1,7,0,0,3,10,5,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306501 : Forces 13 101 13 [1,7,12,0,3,10,5,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step306502 : Forces 13 101 13 [1,7,0,12,3,10,5,11,9,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306503 : Forces 13 101 13 [1,7,0,0,3,10,5,11,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step213949 : Forces 13 101 12 [1,7,0,0,3,10,5,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step306500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306501⟩, step306502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213950 : Forces 13 101 12 [1,7,0,0,3,10,5,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137329 : Forces 13 101 11 [1,7,0,0,3,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step213946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213947⟩, step213948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213949⟩, True.intro⟩, step213950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213951 : Forces 13 101 12 [1,7,0,0,3,0,5,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step213952 : Forces 13 101 12 [1,7,11,0,3,0,5,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step306504 : Forces 13 101 13 [1,7,0,11,3,0,5,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306505 : Forces 13 101 13 [1,7,12,11,3,0,5,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step306506 : Forces 13 101 13 [1,7,0,11,3,12,5,10,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306507 : Forces 13 101 13 [1,7,0,11,3,0,5,10,9,12,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213953 : Forces 13 101 12 [1,7,0,11,3,0,5,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step306504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306505⟩, True.intro⟩, True.intro⟩, step306506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213954 : Forces 13 101 12 [1,7,0,0,3,11,5,10,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step213955 : Forces 13 101 12 [1,7,0,0,3,0,5,10,9,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step137330 : Forces 13 101 11 [1,7,0,0,3,0,5,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step213951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213952⟩, step213953⟩, True.intro⟩, step213954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213956 : Forces 13 101 12 [1,7,0,0,3,0,5,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213957 : Forces 13 101 12 [1,7,11,0,3,0,5,0,9,10,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step213958 : Forces 13 101 12 [1,7,0,11,3,0,5,0,9,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213959 : Forces 13 101 12 [1,7,0,0,3,11,5,0,9,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step213960 : Forces 13 101 12 [1,7,0,0,3,0,5,11,9,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step137331 : Forces 13 101 11 [1,7,0,0,3,0,5,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step213956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213957⟩, step213958⟩, True.intro⟩, step213959⟩, True.intro⟩, step213960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77172 : Forces 13 101 10 [1,7,0,0,3,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step137326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137327⟩, step137328⟩, True.intro⟩, step137329⟩, True.intro⟩, step137330⟩, True.intro⟩, step137331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137332 : Forces 13 101 11 [1,7,0,0,3,0,5,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213961 : Forces 13 101 12 [1,7,10,0,3,0,5,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step213962 : Forces 13 101 12 [1,7,10,11,3,0,5,0,0,9,4,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e3c73143188),(3,p 0x4d121071a318a),(1,p 0x9a2420e)] ?_
  decide +kernel

theorem step213963 : Forces 13 101 12 [1,7,10,0,3,11,5,0,0,9,4,2] [] Required := by
  refine priced 10001 [(1429,p 0x5532107162106),(1428,p 0x134c841c2908),(1429,p 0x4c84202908)] ?_
  decide +kernel

theorem step306508 : Forces 13 101 13 [1,7,10,0,3,0,5,11,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step306509 : Forces 13 101 13 [1,7,10,12,3,0,5,11,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step306510 : Forces 13 101 13 [1,7,10,0,3,12,5,11,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step419538 : Forces 13 101 15 [1,7,10,0,3,0,5,11,12,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step419539 : Forces 13 101 15 [1,7,10,14,3,0,5,11,12,9,4,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step419540 : Forces 13 101 15 [1,7,10,0,3,14,5,11,12,9,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step379191 : Forces 13 101 14 [1,7,10,0,3,0,5,11,12,9,4,2] [] Required := by
  refine splitGap ?_ step419538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419539⟩, True.intro⟩, step419540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306511 : Forces 13 101 13 [1,7,10,0,3,0,5,11,12,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379191
  decide +kernel

theorem step213964 : Forces 13 101 12 [1,7,10,0,3,0,5,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step306508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306509⟩, True.intro⟩, step306510⟩, True.intro⟩, True.intro⟩, step306511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306512 : Forces 13 101 13 [1,7,10,0,3,0,5,0,11,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step306513 : Forces 13 101 13 [1,7,10,12,3,0,5,0,11,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step306514 : Forces 13 101 13 [1,7,10,0,3,12,5,0,11,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step306515 : Forces 13 101 13 [1,7,10,0,3,0,5,12,11,9,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step213965 : Forces 13 101 12 [1,7,10,0,3,0,5,0,11,9,4,2] [] Required := by
  refine splitGap ?_ step306512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306513⟩, True.intro⟩, step306514⟩, True.intro⟩, step306515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137333 : Forces 13 101 11 [1,7,10,0,3,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step213961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213962⟩, True.intro⟩, step213963⟩, True.intro⟩, step213964⟩, step213965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137334 : Forces 13 101 11 [1,7,0,10,3,0,5,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137335 : Forces 13 101 11 [1,7,0,0,3,10,5,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step137336 : Forces 13 101 11 [1,7,0,0,3,0,5,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step213966 : Forces 13 101 12 [1,7,0,0,3,0,5,0,10,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213967 : Forces 13 101 12 [1,7,11,0,3,0,5,0,10,9,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step306516 : Forces 13 101 13 [1,7,0,11,3,0,5,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306517 : Forces 13 101 13 [1,7,12,11,3,0,5,0,10,9,4,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step306518 : Forces 13 101 13 [1,7,0,11,3,12,5,0,10,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step306519 : Forces 13 101 13 [1,7,0,11,3,0,5,12,10,9,4,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step213968 : Forces 13 101 12 [1,7,0,11,3,0,5,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step306516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306517⟩, True.intro⟩, True.intro⟩, step306518⟩, True.intro⟩, step306519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213969 : Forces 13 101 12 [1,7,0,0,3,11,5,0,10,9,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step213970 : Forces 13 101 12 [1,7,0,0,3,0,5,11,10,9,4,2] [] Required := by
  refine priced 10001 [(909,p 0x990628f2c518828c2),(455,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step137337 : Forces 13 101 11 [1,7,0,0,3,0,5,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step213966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213967⟩, step213968⟩, True.intro⟩, step213969⟩, True.intro⟩, step213970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77173 : Forces 13 101 10 [1,7,0,0,3,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step137332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137333⟩, step137334⟩, True.intro⟩, step137335⟩, True.intro⟩, step137336⟩, step137337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36498 : Forces 13 101 9 [1,7,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step77167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77168⟩, step77169⟩, True.intro⟩, step77170⟩, True.intro⟩, step77171⟩, step77172⟩, step77173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16381 : Forces 13 101 8 [1,7,0,0,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step36498
  decide +kernel

end Pure13L101
