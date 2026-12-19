import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80926 : Forces 13 101 10 [1,7,0,0,5,0,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141494 : Forces 13 101 11 [1,7,9,0,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step141495 : Forces 13 101 11 [1,7,9,10,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step219217 : Forces 13 101 12 [1,7,9,0,5,10,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step219218 : Forces 13 101 12 [1,7,9,11,5,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step219219 : Forces 13 101 12 [1,7,9,0,5,10,3,11,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(1667,p 0x94a42908)] ?_
  decide +kernel

theorem step312275 : Forces 13 101 13 [1,7,9,0,5,10,3,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312276 : Forces 13 101 13 [1,7,9,12,5,10,3,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step312277 : Forces 13 101 13 [1,7,9,0,5,10,3,12,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312278 : Forces 13 101 13 [1,7,9,0,5,10,3,0,11,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219220 : Forces 13 101 12 [1,7,9,0,5,10,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step312275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312277⟩, True.intro⟩, step312278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219221 : Forces 13 101 12 [1,7,9,0,5,10,3,0,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141496 : Forces 13 101 11 [1,7,9,0,5,10,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219219⟩, step219220⟩, step219221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219222 : Forces 13 101 12 [1,7,9,0,5,0,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step219223 : Forces 13 101 12 [1,7,9,11,5,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step219224 : Forces 13 101 12 [1,7,9,0,5,11,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step312279 : Forces 13 101 13 [1,7,9,0,5,0,3,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step312280 : Forces 13 101 13 [1,7,9,12,5,0,3,10,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step312281 : Forces 13 101 13 [1,7,9,0,5,12,3,10,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step312282 : Forces 13 101 13 [1,7,9,0,5,0,3,10,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219225 : Forces 13 101 12 [1,7,9,0,5,0,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step312279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312280⟩, True.intro⟩, step312281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219226 : Forces 13 101 12 [1,7,9,0,5,0,3,10,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141497 : Forces 13 101 11 [1,7,9,0,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219223⟩, True.intro⟩, step219224⟩, True.intro⟩, True.intro⟩, step219225⟩, step219226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219227 : Forces 13 101 12 [1,7,9,0,5,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219228 : Forces 13 101 12 [1,7,9,11,5,0,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step219229 : Forces 13 101 12 [1,7,9,0,5,11,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step312283 : Forces 13 101 13 [1,7,9,0,5,0,3,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step312284 : Forces 13 101 13 [1,7,9,12,5,0,3,11,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step312285 : Forces 13 101 13 [1,7,9,0,5,12,3,11,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step312286 : Forces 13 101 13 [1,7,9,0,5,0,3,11,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219230 : Forces 13 101 12 [1,7,9,0,5,0,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step312283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312284⟩, True.intro⟩, step312285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219231 : Forces 13 101 12 [1,7,9,0,5,0,3,0,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141498 : Forces 13 101 11 [1,7,9,0,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219228⟩, True.intro⟩, step219229⟩, True.intro⟩, step219230⟩, True.intro⟩, step219231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141499 : Forces 13 101 11 [1,7,9,0,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step80927 : Forces 13 101 10 [1,7,9,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141495⟩, True.intro⟩, step141496⟩, True.intro⟩, step141497⟩, step141498⟩, step141499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141500 : Forces 13 101 11 [1,7,0,9,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step141501 : Forces 13 101 11 [1,7,10,9,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step219232 : Forces 13 101 12 [1,7,0,9,5,10,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step219233 : Forces 13 101 12 [1,7,11,9,5,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step219234 : Forces 13 101 12 [1,7,0,9,5,10,3,11,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step312287 : Forces 13 101 13 [1,7,0,9,5,10,3,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312288 : Forces 13 101 13 [1,7,12,9,5,10,3,0,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step312289 : Forces 13 101 13 [1,7,0,9,5,10,3,12,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312290 : Forces 13 101 13 [1,7,0,9,5,10,3,0,11,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219235 : Forces 13 101 12 [1,7,0,9,5,10,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step312287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312289⟩, True.intro⟩, step312290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219236 : Forces 13 101 12 [1,7,0,9,5,10,3,0,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step141502 : Forces 13 101 11 [1,7,0,9,5,10,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219234⟩, step219235⟩, step219236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219237 : Forces 13 101 12 [1,7,0,9,5,0,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312291 : Forces 13 101 13 [1,7,11,9,5,0,3,10,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step312292 : Forces 13 101 13 [1,7,11,9,5,12,3,10,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step312293 : Forces 13 101 13 [1,7,11,9,5,0,3,10,12,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step312294 : Forces 13 101 13 [1,7,11,9,5,0,3,10,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219238 : Forces 13 101 12 [1,7,11,9,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step312291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312292⟩, True.intro⟩, True.intro⟩, step312293⟩, step312294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219239 : Forces 13 101 12 [1,7,0,9,5,11,3,10,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step312295 : Forces 13 101 13 [1,7,0,9,5,0,3,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312296 : Forces 13 101 13 [1,7,12,9,5,0,3,10,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step312297 : Forces 13 101 13 [1,7,0,9,5,12,3,10,11,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step312298 : Forces 13 101 13 [1,7,0,9,5,0,3,10,11,12,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219240 : Forces 13 101 12 [1,7,0,9,5,0,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step312295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312296⟩, True.intro⟩, True.intro⟩, step312297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312299 : Forces 13 101 13 [1,7,0,9,5,0,3,10,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447542 : Forces 13 101 17 [1,7,12,9,5,0,3,10,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447543 : Forces 13 101 17 [1,7,12,9,5,16,3,10,0,11,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step447544 : Forces 13 101 17 [1,7,12,9,5,0,3,10,16,11,4,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step440025 : Forces 13 101 16 [1,7,12,9,5,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step447542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447543⟩, True.intro⟩, True.intro⟩, step447544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421662 : Forces 13 101 15 [1,7,12,9,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step440025
  decide +kernel

theorem step383280 : Forces 13 101 14 [1,7,12,9,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step421662
  decide +kernel

theorem step312300 : Forces 13 101 13 [1,7,12,9,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step383280
  decide +kernel

theorem step312301 : Forces 13 101 13 [1,7,0,9,5,12,3,10,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step312302 : Forces 13 101 13 [1,7,0,9,5,0,3,10,12,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219241 : Forces 13 101 12 [1,7,0,9,5,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step312299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312300⟩, True.intro⟩, True.intro⟩, step312301⟩, True.intro⟩, True.intro⟩, step312302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141503 : Forces 13 101 11 [1,7,0,9,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219238⟩, True.intro⟩, True.intro⟩, step219239⟩, True.intro⟩, True.intro⟩, step219240⟩, step219241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219242 : Forces 13 101 12 [1,7,0,9,5,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312303 : Forces 13 101 13 [1,7,11,9,5,0,3,0,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312304 : Forces 13 101 13 [1,7,11,9,5,12,3,0,10,0,4,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step312305 : Forces 13 101 13 [1,7,11,9,5,0,3,12,10,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step312306 : Forces 13 101 13 [1,7,11,9,5,0,3,0,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219243 : Forces 13 101 12 [1,7,11,9,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step312303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312304⟩, True.intro⟩, step312305⟩, True.intro⟩, step312306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219244 : Forces 13 101 12 [1,7,0,9,5,11,3,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step219245 : Forces 13 101 12 [1,7,0,9,5,0,3,11,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step312307 : Forces 13 101 13 [1,7,0,9,5,0,3,0,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312308 : Forces 13 101 13 [1,7,12,9,5,0,3,0,10,11,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step312309 : Forces 13 101 13 [1,7,0,9,5,12,3,0,10,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step312310 : Forces 13 101 13 [1,7,0,9,5,0,3,12,10,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step219246 : Forces 13 101 12 [1,7,0,9,5,0,3,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step312307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312308⟩, True.intro⟩, True.intro⟩, step312309⟩, True.intro⟩, step312310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141504 : Forces 13 101 11 [1,7,0,9,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219243⟩, True.intro⟩, True.intro⟩, step219244⟩, True.intro⟩, step219245⟩, True.intro⟩, step219246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141505 : Forces 13 101 11 [1,7,0,9,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step80928 : Forces 13 101 10 [1,7,0,9,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141501⟩, True.intro⟩, True.intro⟩, step141502⟩, True.intro⟩, step141503⟩, step141504⟩, step141505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141506 : Forces 13 101 11 [1,7,0,0,5,9,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step141507 : Forces 13 101 11 [1,7,10,0,5,9,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step141508 : Forces 13 101 11 [1,7,0,10,5,9,3,0,0,0,4,2] [] Required := by
  refine priced 16 [(2,p 0xcb29928388418420a2c418820c2),(1,p 0x65344841c18c6),(1,p 0x55344841c18c6)] ?_
  decide +kernel

theorem step141509 : Forces 13 101 11 [1,7,0,0,5,9,3,10,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step219247 : Forces 13 101 12 [1,7,0,0,5,9,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step383281 : Forces 13 101 14 [1,7,11,0,5,9,3,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383282 : Forces 13 101 14 [1,7,11,13,5,9,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440026 : Forces 13 101 16 [1,7,11,0,5,9,3,13,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440027 : Forces 13 101 16 [1,7,11,15,5,9,3,13,10,0,4,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step440028 : Forces 13 101 16 [1,7,11,0,5,9,3,13,10,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421663 : Forces 13 101 15 [1,7,11,0,5,9,3,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step440026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383283 : Forces 13 101 14 [1,7,11,0,5,9,3,13,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step421663
  decide +kernel

theorem step383284 : Forces 13 101 14 [1,7,11,0,5,9,3,0,10,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312311 : Forces 13 101 13 [1,7,11,0,5,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step383281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383283⟩, True.intro⟩, step383284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219248 : Forces 13 101 12 [1,7,11,0,5,9,3,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312311
  decide +kernel

theorem step383285 : Forces 13 101 14 [1,7,0,11,5,9,3,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383286 : Forces 13 101 14 [1,7,13,11,5,9,3,0,10,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step383287 : Forces 13 101 14 [1,7,0,11,5,9,3,13,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step383288 : Forces 13 101 14 [1,7,0,11,5,9,3,0,10,13,4,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step312312 : Forces 13 101 13 [1,7,0,11,5,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step383285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383287⟩, True.intro⟩, step383288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219249 : Forces 13 101 12 [1,7,0,11,5,9,3,0,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312312
  decide +kernel

theorem step219250 : Forces 13 101 12 [1,7,0,0,5,9,3,11,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step219251 : Forces 13 101 12 [1,7,0,0,5,9,3,0,10,11,4,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step141510 : Forces 13 101 11 [1,7,0,0,5,9,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219248⟩, step219249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219250⟩, True.intro⟩, step219251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141511 : Forces 13 101 11 [1,7,0,0,5,9,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step80929 : Forces 13 101 10 [1,7,0,0,5,9,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141507⟩, step141508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141509⟩, step141510⟩, step141511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141512 : Forces 13 101 11 [1,7,0,0,5,0,3,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step219252 : Forces 13 101 12 [1,7,10,0,5,0,3,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383289 : Forces 13 101 14 [1,7,10,11,5,0,3,9,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383290 : Forces 13 101 14 [1,7,10,11,5,13,3,9,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step421664 : Forces 13 101 15 [1,7,10,11,5,0,3,9,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421665 : Forces 13 101 15 [1,7,10,11,5,14,3,9,13,0,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step421666 : Forces 13 101 15 [1,7,10,11,5,0,3,9,13,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step383291 : Forces 13 101 14 [1,7,10,11,5,0,3,9,13,0,4,2] [] Required := by
  refine splitGap ?_ step421664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383292 : Forces 13 101 14 [1,7,10,11,5,0,3,9,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312313 : Forces 13 101 13 [1,7,10,11,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step383289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383290⟩, True.intro⟩, True.intro⟩, step383291⟩, step383292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219253 : Forces 13 101 12 [1,7,10,11,5,0,3,9,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312313
  decide +kernel

theorem step219254 : Forces 13 101 12 [1,7,10,0,5,11,3,9,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step383293 : Forces 13 101 14 [1,7,10,0,5,0,3,9,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step383294 : Forces 13 101 14 [1,7,10,13,5,0,3,9,11,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step383295 : Forces 13 101 14 [1,7,10,0,5,13,3,9,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step383296 : Forces 13 101 14 [1,7,10,0,5,0,3,9,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312314 : Forces 13 101 13 [1,7,10,0,5,0,3,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step383293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383294⟩, True.intro⟩, step383295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219255 : Forces 13 101 12 [1,7,10,0,5,0,3,9,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312314
  decide +kernel

theorem step219256 : Forces 13 101 12 [1,7,10,0,5,0,3,9,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141513 : Forces 13 101 11 [1,7,10,0,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step219252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219253⟩, True.intro⟩, step219254⟩, True.intro⟩, True.intro⟩, step219255⟩, step219256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219257 : Forces 13 101 12 [1,7,0,10,5,0,3,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383297 : Forces 13 101 14 [1,7,11,10,5,0,3,9,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383298 : Forces 13 101 14 [1,7,11,10,5,13,3,9,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step421667 : Forces 13 101 15 [1,7,11,10,5,0,3,9,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421668 : Forces 13 101 15 [1,7,11,10,5,14,3,9,13,0,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step421669 : Forces 13 101 15 [1,7,11,10,5,0,3,9,13,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step383299 : Forces 13 101 14 [1,7,11,10,5,0,3,9,13,0,4,2] [] Required := by
  refine splitGap ?_ step421667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383300 : Forces 13 101 14 [1,7,11,10,5,0,3,9,0,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312315 : Forces 13 101 13 [1,7,11,10,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step383297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383298⟩, True.intro⟩, True.intro⟩, step383299⟩, step383300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219258 : Forces 13 101 12 [1,7,11,10,5,0,3,9,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312315
  decide +kernel

theorem step219259 : Forces 13 101 12 [1,7,0,10,5,11,3,9,0,0,4,2] [] Required := by
  refine priced 9996 [(526,p 0xcb2625031271493094944a4844718838c2),(1579,p 0x5c94a418c6)] ?_
  decide +kernel

theorem step383301 : Forces 13 101 14 [1,7,0,10,5,0,3,9,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383302 : Forces 13 101 14 [1,7,13,10,5,0,3,9,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step383303 : Forces 13 101 14 [1,7,0,10,5,13,3,9,11,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step383304 : Forces 13 101 14 [1,7,0,10,5,0,3,9,11,13,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312316 : Forces 13 101 13 [1,7,0,10,5,0,3,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step383301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383302⟩, True.intro⟩, True.intro⟩, step383303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219260 : Forces 13 101 12 [1,7,0,10,5,0,3,9,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312316
  decide +kernel

theorem step219261 : Forces 13 101 12 [1,7,0,10,5,0,3,9,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141514 : Forces 13 101 11 [1,7,0,10,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step219257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219258⟩, True.intro⟩, True.intro⟩, step219259⟩, True.intro⟩, True.intro⟩, step219260⟩, step219261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141515 : Forces 13 101 11 [1,7,0,0,5,10,3,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step219262 : Forces 13 101 12 [1,7,0,0,5,0,3,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step219263 : Forces 13 101 12 [1,7,11,0,5,0,3,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step383305 : Forces 13 101 14 [1,7,0,11,5,0,3,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421670 : Forces 13 101 15 [1,7,13,11,5,0,3,9,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421671 : Forces 13 101 15 [1,7,13,11,5,14,3,9,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step421672 : Forces 13 101 15 [1,7,13,11,5,0,3,9,10,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step383306 : Forces 13 101 14 [1,7,13,11,5,0,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step421670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383307 : Forces 13 101 14 [1,7,0,11,5,13,3,9,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step383308 : Forces 13 101 14 [1,7,0,11,5,0,3,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step312317 : Forces 13 101 13 [1,7,0,11,5,0,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step383305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383306⟩, True.intro⟩, True.intro⟩, step383307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219264 : Forces 13 101 12 [1,7,0,11,5,0,3,9,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step312317
  decide +kernel

theorem step219265 : Forces 13 101 12 [1,7,0,0,5,11,3,9,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step219266 : Forces 13 101 12 [1,7,0,0,5,0,3,9,10,11,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141516 : Forces 13 101 11 [1,7,0,0,5,0,3,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step219262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219263⟩, step219264⟩, True.intro⟩, step219265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219267 : Forces 13 101 12 [1,7,0,0,5,0,3,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383309 : Forces 13 101 14 [1,7,11,0,5,0,3,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383310 : Forces 13 101 14 [1,7,11,13,5,0,3,9,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step383311 : Forces 13 101 14 [1,7,11,0,5,13,3,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step440029 : Forces 13 101 16 [1,7,11,0,5,0,3,9,13,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step440030 : Forces 13 101 16 [1,7,11,15,5,0,3,9,13,10,4,2] [] Required := by
  refine collision 1 5 7 12 38 ?_
  decide +kernel

theorem step440031 : Forces 13 101 16 [1,7,11,0,5,15,3,9,13,10,4,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step421673 : Forces 13 101 15 [1,7,11,0,5,0,3,9,13,10,4,2] [] Required := by
  refine splitGap ?_ step440029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440030⟩, True.intro⟩, step440031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383312 : Forces 13 101 14 [1,7,11,0,5,0,3,9,13,10,4,2] [] Required := by
  refine advance 9 11 ?_ step421673
  decide +kernel

theorem step312318 : Forces 13 101 13 [1,7,11,0,5,0,3,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step383309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383310⟩, True.intro⟩, step383311⟩, True.intro⟩, True.intro⟩, step383312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219268 : Forces 13 101 12 [1,7,11,0,5,0,3,9,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step312318
  decide +kernel

theorem step219269 : Forces 13 101 12 [1,7,0,11,5,0,3,9,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step219270 : Forces 13 101 12 [1,7,0,0,5,11,3,9,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step219271 : Forces 13 101 12 [1,7,0,0,5,0,3,9,11,10,4,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141517 : Forces 13 101 11 [1,7,0,0,5,0,3,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step219267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219268⟩, step219269⟩, True.intro⟩, step219270⟩, True.intro⟩, True.intro⟩, step219271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80930 : Forces 13 101 10 [1,7,0,0,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step141512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141513⟩, step141514⟩, True.intro⟩, step141515⟩, True.intro⟩, True.intro⟩, step141516⟩, step141517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141518 : Forces 13 101 11 [1,7,0,0,5,0,3,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219272 : Forces 13 101 12 [1,7,10,0,5,0,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312319 : Forces 13 101 13 [1,7,10,11,5,0,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312320 : Forces 13 101 13 [1,7,10,11,5,12,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step312321 : Forces 13 101 13 [1,7,10,11,5,0,3,12,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step312322 : Forces 13 101 13 [1,7,10,11,5,0,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219273 : Forces 13 101 12 [1,7,10,11,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312320⟩, True.intro⟩, step312321⟩, True.intro⟩, step312322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312323 : Forces 13 101 13 [1,7,10,0,5,11,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312324 : Forces 13 101 13 [1,7,10,12,5,11,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step383313 : Forces 13 101 14 [1,7,10,0,5,11,3,12,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step383314 : Forces 13 101 14 [1,7,10,13,5,11,3,12,9,0,4,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step383315 : Forces 13 101 14 [1,7,10,0,5,11,3,12,9,13,4,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step312325 : Forces 13 101 13 [1,7,10,0,5,11,3,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step383313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312326 : Forces 13 101 13 [1,7,10,0,5,11,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219274 : Forces 13 101 12 [1,7,10,0,5,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312325⟩, True.intro⟩, step312326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312327 : Forces 13 101 13 [1,7,10,0,5,0,3,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step312328 : Forces 13 101 13 [1,7,10,12,5,0,3,11,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step312329 : Forces 13 101 13 [1,7,10,0,5,12,3,11,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step312330 : Forces 13 101 13 [1,7,10,0,5,0,3,11,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219275 : Forces 13 101 12 [1,7,10,0,5,0,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step312327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312328⟩, True.intro⟩, step312329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219276 : Forces 13 101 12 [1,7,10,0,5,0,3,0,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141519 : Forces 13 101 11 [1,7,10,0,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219273⟩, True.intro⟩, step219274⟩, True.intro⟩, step219275⟩, True.intro⟩, step219276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219277 : Forces 13 101 12 [1,7,0,10,5,0,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312331 : Forces 13 101 13 [1,7,11,10,5,0,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312332 : Forces 13 101 13 [1,7,11,10,5,12,3,0,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312333 : Forces 13 101 13 [1,7,11,10,5,0,3,12,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step312334 : Forces 13 101 13 [1,7,11,10,5,0,3,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219278 : Forces 13 101 12 [1,7,11,10,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312332⟩, True.intro⟩, step312333⟩, True.intro⟩, step312334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312335 : Forces 13 101 13 [1,7,0,10,5,11,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312336 : Forces 13 101 13 [1,7,12,10,5,11,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step312337 : Forces 13 101 13 [1,7,0,10,5,11,3,12,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step312338 : Forces 13 101 13 [1,7,0,10,5,11,3,0,9,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step219279 : Forces 13 101 12 [1,7,0,10,5,11,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312337⟩, True.intro⟩, step312338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312339 : Forces 13 101 13 [1,7,0,10,5,0,3,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312340 : Forces 13 101 13 [1,7,12,10,5,0,3,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step312341 : Forces 13 101 13 [1,7,0,10,5,12,3,11,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step312342 : Forces 13 101 13 [1,7,0,10,5,0,3,11,9,12,4,2] [] Required := by
  refine priced 5001 [(469,p 0x4c831439882c518828c2),(156,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step219280 : Forces 13 101 12 [1,7,0,10,5,0,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step312339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312340⟩, True.intro⟩, True.intro⟩, step312341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219281 : Forces 13 101 12 [1,7,0,10,5,0,3,0,9,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141520 : Forces 13 101 11 [1,7,0,10,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219278⟩, True.intro⟩, True.intro⟩, step219279⟩, True.intro⟩, step219280⟩, True.intro⟩, step219281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219282 : Forces 13 101 12 [1,7,0,0,5,10,3,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step219283 : Forces 13 101 12 [1,7,11,0,5,10,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step312343 : Forces 13 101 13 [1,7,0,11,5,10,3,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312344 : Forces 13 101 13 [1,7,12,11,5,10,3,0,9,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312345 : Forces 13 101 13 [1,7,0,11,5,10,3,12,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312346 : Forces 13 101 13 [1,7,0,11,5,10,3,0,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219284 : Forces 13 101 12 [1,7,0,11,5,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step312343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312345⟩, True.intro⟩, step312346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312347 : Forces 13 101 13 [1,7,0,0,5,10,3,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step312348 : Forces 13 101 13 [1,7,12,0,5,10,3,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step312349 : Forces 13 101 13 [1,7,0,12,5,10,3,11,9,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step312350 : Forces 13 101 13 [1,7,0,0,5,10,3,11,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219285 : Forces 13 101 12 [1,7,0,0,5,10,3,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step312347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312348⟩, step312349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219286 : Forces 13 101 12 [1,7,0,0,5,10,3,0,9,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step141521 : Forces 13 101 11 [1,7,0,0,5,10,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step219282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219283⟩, step219284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219285⟩, True.intro⟩, step219286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219287 : Forces 13 101 12 [1,7,0,0,5,0,3,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step219288 : Forces 13 101 12 [1,7,11,0,5,0,3,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step312351 : Forces 13 101 13 [1,7,0,11,5,0,3,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312352 : Forces 13 101 13 [1,7,12,11,5,0,3,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312353 : Forces 13 101 13 [1,7,0,11,5,12,3,10,9,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step312354 : Forces 13 101 13 [1,7,0,11,5,0,3,10,9,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219289 : Forces 13 101 12 [1,7,0,11,5,0,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step312351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312352⟩, True.intro⟩, True.intro⟩, step312353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219290 : Forces 13 101 12 [1,7,0,0,5,11,3,10,9,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step219291 : Forces 13 101 12 [1,7,0,0,5,0,3,10,9,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141522 : Forces 13 101 11 [1,7,0,0,5,0,3,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step219287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219288⟩, step219289⟩, True.intro⟩, step219290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219292 : Forces 13 101 12 [1,7,0,0,5,0,3,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219293 : Forces 13 101 12 [1,7,11,0,5,0,3,0,9,10,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step219294 : Forces 13 101 12 [1,7,0,11,5,0,3,0,9,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step219295 : Forces 13 101 12 [1,7,0,0,5,11,3,0,9,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step219296 : Forces 13 101 12 [1,7,0,0,5,0,3,11,9,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step141523 : Forces 13 101 11 [1,7,0,0,5,0,3,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step219292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219293⟩, step219294⟩, True.intro⟩, step219295⟩, True.intro⟩, step219296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80931 : Forces 13 101 10 [1,7,0,0,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step141518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141519⟩, step141520⟩, True.intro⟩, step141521⟩, True.intro⟩, step141522⟩, True.intro⟩, step141523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141524 : Forces 13 101 11 [1,7,0,0,5,0,3,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219297 : Forces 13 101 12 [1,7,10,0,5,0,3,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step312355 : Forces 13 101 13 [1,7,10,11,5,0,3,0,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step312356 : Forces 13 101 13 [1,7,10,11,5,12,3,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step312357 : Forces 13 101 13 [1,7,10,11,5,0,3,12,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step312358 : Forces 13 101 13 [1,7,10,11,5,0,3,0,12,9,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step219298 : Forces 13 101 12 [1,7,10,11,5,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step312355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312356⟩, True.intro⟩, step312357⟩, step312358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219299 : Forces 13 101 12 [1,7,10,0,5,11,3,0,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x5512107122106)] ?_
  decide +kernel

theorem step312359 : Forces 13 101 13 [1,7,10,0,5,0,3,11,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step312360 : Forces 13 101 13 [1,7,10,12,5,0,3,11,0,9,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step312361 : Forces 13 101 13 [1,7,10,0,5,12,3,11,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step447545 : Forces 13 101 17 [1,7,10,0,5,0,3,11,12,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447546 : Forces 13 101 17 [1,7,10,16,5,0,3,11,12,9,4,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step447547 : Forces 13 101 17 [1,7,10,0,5,16,3,11,12,9,4,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step440032 : Forces 13 101 16 [1,7,10,0,5,0,3,11,12,9,4,2] [] Required := by
  refine splitGap ?_ step447545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447546⟩, True.intro⟩, step447547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421674 : Forces 13 101 15 [1,7,10,0,5,0,3,11,12,9,4,2] [] Required := by
  refine advance 9 12 ?_ step440032
  decide +kernel

theorem step383316 : Forces 13 101 14 [1,7,10,0,5,0,3,11,12,9,4,2] [] Required := by
  refine advance 6 8 ?_ step421674
  decide +kernel

theorem step312362 : Forces 13 101 13 [1,7,10,0,5,0,3,11,12,9,4,2] [] Required := by
  refine advance 9 11 ?_ step383316
  decide +kernel

theorem step219300 : Forces 13 101 12 [1,7,10,0,5,0,3,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step312359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312360⟩, True.intro⟩, step312361⟩, True.intro⟩, True.intro⟩, step312362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312363 : Forces 13 101 13 [1,7,10,0,5,0,3,0,11,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step312364 : Forces 13 101 13 [1,7,10,12,5,0,3,0,11,9,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step312365 : Forces 13 101 13 [1,7,10,0,5,12,3,0,11,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step312366 : Forces 13 101 13 [1,7,10,0,5,0,3,12,11,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step219301 : Forces 13 101 12 [1,7,10,0,5,0,3,0,11,9,4,2] [] Required := by
  refine splitGap ?_ step312363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312364⟩, True.intro⟩, step312365⟩, True.intro⟩, step312366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141525 : Forces 13 101 11 [1,7,10,0,5,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step219297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219298⟩, True.intro⟩, step219299⟩, True.intro⟩, step219300⟩, step219301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141526 : Forces 13 101 11 [1,7,0,10,5,0,3,0,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step141527 : Forces 13 101 11 [1,7,0,0,5,10,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step141528 : Forces 13 101 11 [1,7,0,0,5,0,3,10,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step219302 : Forces 13 101 12 [1,7,0,0,5,0,3,0,10,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219303 : Forces 13 101 12 [1,7,11,0,5,0,3,0,10,9,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step312367 : Forces 13 101 13 [1,7,0,11,5,0,3,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312368 : Forces 13 101 13 [1,7,12,11,5,0,3,0,10,9,4,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step312369 : Forces 13 101 13 [1,7,0,11,5,12,3,0,10,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step312370 : Forces 13 101 13 [1,7,0,11,5,0,3,12,10,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step219304 : Forces 13 101 12 [1,7,0,11,5,0,3,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step312367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312368⟩, True.intro⟩, True.intro⟩, step312369⟩, True.intro⟩, step312370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219305 : Forces 13 101 12 [1,7,0,0,5,11,3,0,10,9,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step219306 : Forces 13 101 12 [1,7,0,0,5,0,3,11,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141529 : Forces 13 101 11 [1,7,0,0,5,0,3,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step219302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219303⟩, step219304⟩, True.intro⟩, step219305⟩, True.intro⟩, step219306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80932 : Forces 13 101 10 [1,7,0,0,5,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step141524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141525⟩, step141526⟩, True.intro⟩, step141527⟩, True.intro⟩, step141528⟩, step141529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38623 : Forces 13 101 9 [1,7,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80927⟩, step80928⟩, True.intro⟩, step80929⟩, True.intro⟩, step80930⟩, step80931⟩, step80932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17363 : Forces 13 101 8 [1,7,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step38623
  decide +kernel

end Pure13L101
