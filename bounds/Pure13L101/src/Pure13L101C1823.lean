import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45375 : Forces 13 101 9 [2,1,0,6,0,0,7,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45376 : Forces 13 101 9 [2,1,8,6,0,0,7,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156601 : Forces 13 101 11 [2,1,0,6,8,0,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156602 : Forces 13 101 11 [2,1,10,6,8,0,7,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step238247 : Forces 13 101 12 [2,1,0,6,8,10,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238248 : Forces 13 101 12 [2,1,11,6,8,10,7,0,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step238249 : Forces 13 101 12 [2,1,0,6,8,10,7,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step333595 : Forces 13 101 13 [2,1,0,6,8,10,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333596 : Forces 13 101 13 [2,1,12,6,8,10,7,0,11,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step396286 : Forces 13 101 14 [2,1,0,6,8,10,7,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396287 : Forces 13 101 14 [2,1,13,6,8,10,7,12,11,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step396288 : Forces 13 101 14 [2,1,0,6,8,10,7,12,11,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step333597 : Forces 13 101 13 [2,1,0,6,8,10,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step396286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333598 : Forces 13 101 13 [2,1,0,6,8,10,7,0,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238250 : Forces 13 101 12 [2,1,0,6,8,10,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333597⟩, True.intro⟩, step333598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333599 : Forces 13 101 13 [2,1,0,6,8,10,7,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step333600 : Forces 13 101 13 [2,1,12,6,8,10,7,0,0,11,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step396289 : Forces 13 101 14 [2,1,0,6,8,10,7,12,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396290 : Forces 13 101 14 [2,1,13,6,8,10,7,12,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396291 : Forces 13 101 14 [2,1,0,6,8,10,7,12,13,11,5,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step333601 : Forces 13 101 13 [2,1,0,6,8,10,7,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step396289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396292 : Forces 13 101 14 [2,1,0,6,8,10,7,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396293 : Forces 13 101 14 [2,1,13,6,8,10,7,0,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396294 : Forces 13 101 14 [2,1,0,6,8,10,7,13,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step333602 : Forces 13 101 13 [2,1,0,6,8,10,7,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step396292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238251 : Forces 13 101 12 [2,1,0,6,8,10,7,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step333599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333601⟩, step333602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156603 : Forces 13 101 11 [2,1,0,6,8,10,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238249⟩, step238250⟩, step238251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238252 : Forces 13 101 12 [2,1,0,6,8,0,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238253 : Forces 13 101 12 [2,1,11,6,8,0,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step333603 : Forces 13 101 13 [2,1,0,6,8,11,7,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333604 : Forces 13 101 13 [2,1,12,6,8,11,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step396295 : Forces 13 101 14 [2,1,0,6,8,11,7,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396296 : Forces 13 101 14 [2,1,13,6,8,11,7,10,12,0,5,4] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step396297 : Forces 13 101 14 [2,1,0,6,8,11,7,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step333605 : Forces 13 101 13 [2,1,0,6,8,11,7,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step396295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333606 : Forces 13 101 13 [2,1,0,6,8,11,7,10,0,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step238254 : Forces 13 101 12 [2,1,0,6,8,11,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step333603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333605⟩, step333606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333607 : Forces 13 101 13 [2,1,0,6,8,0,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333608 : Forces 13 101 13 [2,1,12,6,8,0,7,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step396298 : Forces 13 101 14 [2,1,0,6,8,12,7,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396299 : Forces 13 101 14 [2,1,13,6,8,12,7,10,11,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step396300 : Forces 13 101 14 [2,1,0,6,8,12,7,10,11,13,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step333609 : Forces 13 101 13 [2,1,0,6,8,12,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step396298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333610 : Forces 13 101 13 [2,1,0,6,8,0,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238255 : Forces 13 101 12 [2,1,0,6,8,0,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step333607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333608⟩, True.intro⟩, True.intro⟩, step333609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333611 : Forces 13 101 13 [2,1,0,6,8,0,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333612 : Forces 13 101 13 [2,1,12,6,8,0,7,10,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step333613 : Forces 13 101 13 [2,1,0,6,8,12,7,10,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step396301 : Forces 13 101 14 [2,1,0,6,8,0,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396302 : Forces 13 101 14 [2,1,13,6,8,0,7,10,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396303 : Forces 13 101 14 [2,1,0,6,8,13,7,10,12,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step333614 : Forces 13 101 13 [2,1,0,6,8,0,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step396301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396302⟩, True.intro⟩, True.intro⟩, step396303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238256 : Forces 13 101 12 [2,1,0,6,8,0,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step333611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333612⟩, True.intro⟩, True.intro⟩, step333613⟩, True.intro⟩, True.intro⟩, step333614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156604 : Forces 13 101 11 [2,1,0,6,8,0,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238253⟩, True.intro⟩, True.intro⟩, step238254⟩, True.intro⟩, True.intro⟩, step238255⟩, step238256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238257 : Forces 13 101 12 [2,1,0,6,8,0,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238258 : Forces 13 101 12 [2,1,11,6,8,0,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step333615 : Forces 13 101 13 [2,1,0,6,8,11,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333616 : Forces 13 101 13 [2,1,12,6,8,11,7,0,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333617 : Forces 13 101 13 [2,1,0,6,8,11,7,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396304 : Forces 13 101 14 [2,1,0,6,8,11,7,0,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396305 : Forces 13 101 14 [2,1,13,6,8,11,7,0,10,12,5,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step396306 : Forces 13 101 14 [2,1,0,6,8,11,7,13,10,12,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step333618 : Forces 13 101 13 [2,1,0,6,8,11,7,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step396304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238259 : Forces 13 101 12 [2,1,0,6,8,11,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333617⟩, True.intro⟩, step333618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333619 : Forces 13 101 13 [2,1,0,6,8,0,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333620 : Forces 13 101 13 [2,1,12,6,8,0,7,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step396307 : Forces 13 101 14 [2,1,0,6,8,12,7,11,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396308 : Forces 13 101 14 [2,1,13,6,8,12,7,11,10,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step396309 : Forces 13 101 14 [2,1,0,6,8,12,7,11,10,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step333621 : Forces 13 101 13 [2,1,0,6,8,12,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step396307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333622 : Forces 13 101 13 [2,1,0,6,8,0,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238260 : Forces 13 101 12 [2,1,0,6,8,0,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step333619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333620⟩, True.intro⟩, True.intro⟩, step333621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333623 : Forces 13 101 13 [2,1,0,6,8,0,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333624 : Forces 13 101 13 [2,1,12,6,8,0,7,0,10,11,5,4] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step333625 : Forces 13 101 13 [2,1,0,6,8,12,7,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step396310 : Forces 13 101 14 [2,1,0,6,8,0,7,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396311 : Forces 13 101 14 [2,1,13,6,8,0,7,12,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396312 : Forces 13 101 14 [2,1,0,6,8,13,7,12,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step333626 : Forces 13 101 13 [2,1,0,6,8,0,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step396310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396311⟩, True.intro⟩, True.intro⟩, step396312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238261 : Forces 13 101 12 [2,1,0,6,8,0,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step333623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333624⟩, True.intro⟩, True.intro⟩, step333625⟩, True.intro⟩, step333626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156605 : Forces 13 101 11 [2,1,0,6,8,0,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238258⟩, True.intro⟩, True.intro⟩, step238259⟩, True.intro⟩, step238260⟩, True.intro⟩, step238261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238262 : Forces 13 101 12 [2,1,0,6,8,0,7,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238263 : Forces 13 101 12 [2,1,11,6,8,0,7,0,0,10,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step238264 : Forces 13 101 12 [2,1,0,6,8,11,7,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step333627 : Forces 13 101 13 [2,1,0,6,8,0,7,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333628 : Forces 13 101 13 [2,1,12,6,8,0,7,11,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step333629 : Forces 13 101 13 [2,1,0,6,8,12,7,11,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step396313 : Forces 13 101 14 [2,1,0,6,8,0,7,11,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396314 : Forces 13 101 14 [2,1,13,6,8,0,7,11,12,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step396315 : Forces 13 101 14 [2,1,0,6,8,13,7,11,12,10,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step333630 : Forces 13 101 13 [2,1,0,6,8,0,7,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step396313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396314⟩, True.intro⟩, True.intro⟩, step396315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238265 : Forces 13 101 12 [2,1,0,6,8,0,7,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step333627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333628⟩, True.intro⟩, True.intro⟩, step333629⟩, True.intro⟩, True.intro⟩, step333630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333631 : Forces 13 101 13 [2,1,0,6,8,0,7,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333632 : Forces 13 101 13 [2,1,12,6,8,0,7,0,11,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step333633 : Forces 13 101 13 [2,1,0,6,8,12,7,0,11,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step333634 : Forces 13 101 13 [2,1,0,6,8,0,7,12,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238266 : Forces 13 101 12 [2,1,0,6,8,0,7,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step333631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333632⟩, True.intro⟩, True.intro⟩, step333633⟩, True.intro⟩, step333634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156606 : Forces 13 101 11 [2,1,0,6,8,0,7,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step238262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238263⟩, True.intro⟩, True.intro⟩, step238264⟩, True.intro⟩, step238265⟩, step238266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93616 : Forces 13 101 10 [2,1,0,6,8,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156602⟩, True.intro⟩, True.intro⟩, step156603⟩, True.intro⟩, step156604⟩, step156605⟩, step156606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45377 : Forces 13 101 9 [2,1,0,6,8,0,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93616
  decide +kernel

theorem step156607 : Forces 13 101 11 [2,1,0,6,0,8,7,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156608 : Forces 13 101 11 [2,1,10,6,0,8,7,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step238267 : Forces 13 101 12 [2,1,0,6,10,8,7,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238268 : Forces 13 101 12 [2,1,11,6,10,8,7,0,0,0,5,4] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step238269 : Forces 13 101 12 [2,1,0,6,10,8,7,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step333635 : Forces 13 101 13 [2,1,0,6,10,8,7,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333636 : Forces 13 101 13 [2,1,12,6,10,8,7,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396316 : Forces 13 101 14 [2,1,0,6,10,8,7,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396317 : Forces 13 101 14 [2,1,13,6,10,8,7,12,11,0,5,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step396318 : Forces 13 101 14 [2,1,0,6,10,8,7,12,11,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step333637 : Forces 13 101 13 [2,1,0,6,10,8,7,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step396316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396319 : Forces 13 101 14 [2,1,0,6,10,8,7,0,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396320 : Forces 13 101 14 [2,1,13,6,10,8,7,0,11,12,5,4] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step396321 : Forces 13 101 14 [2,1,0,6,10,8,7,13,11,12,5,4] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step333638 : Forces 13 101 13 [2,1,0,6,10,8,7,0,11,12,5,4] [] Required := by
  refine splitGap ?_ step396319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238270 : Forces 13 101 12 [2,1,0,6,10,8,7,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333637⟩, True.intro⟩, step333638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238271 : Forces 13 101 12 [2,1,0,6,10,8,7,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156609 : Forces 13 101 11 [2,1,0,6,10,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238269⟩, step238270⟩, step238271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238272 : Forces 13 101 12 [2,1,0,6,0,8,7,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238273 : Forces 13 101 12 [2,1,11,6,0,8,7,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step238274 : Forces 13 101 12 [2,1,0,6,11,8,7,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step333639 : Forces 13 101 13 [2,1,0,6,0,8,7,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333640 : Forces 13 101 13 [2,1,12,6,0,8,7,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step396322 : Forces 13 101 14 [2,1,0,6,12,8,7,10,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396323 : Forces 13 101 14 [2,1,13,6,12,8,7,10,11,0,5,4] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step396324 : Forces 13 101 14 [2,1,0,6,12,8,7,10,11,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step333641 : Forces 13 101 13 [2,1,0,6,12,8,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step396322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333642 : Forces 13 101 13 [2,1,0,6,0,8,7,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238275 : Forces 13 101 12 [2,1,0,6,0,8,7,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step333639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333640⟩, True.intro⟩, step333641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333643 : Forces 13 101 13 [2,1,0,6,0,8,7,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333644 : Forces 13 101 13 [2,1,12,6,0,8,7,10,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333645 : Forces 13 101 13 [2,1,0,6,12,8,7,10,0,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step396325 : Forces 13 101 14 [2,1,0,6,0,8,7,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396326 : Forces 13 101 14 [2,1,13,6,0,8,7,10,12,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396327 : Forces 13 101 14 [2,1,0,6,13,8,7,10,12,11,5,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step333646 : Forces 13 101 13 [2,1,0,6,0,8,7,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step396325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396326⟩, True.intro⟩, step396327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238276 : Forces 13 101 12 [2,1,0,6,0,8,7,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step333643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333644⟩, True.intro⟩, step333645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156610 : Forces 13 101 11 [2,1,0,6,0,8,7,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238273⟩, True.intro⟩, step238274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238275⟩, step238276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238277 : Forces 13 101 12 [2,1,0,6,0,8,7,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238278 : Forces 13 101 12 [2,1,11,6,0,8,7,0,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step333647 : Forces 13 101 13 [2,1,0,6,11,8,7,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333648 : Forces 13 101 13 [2,1,12,6,11,8,7,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333649 : Forces 13 101 13 [2,1,0,6,11,8,7,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step333650 : Forces 13 101 13 [2,1,0,6,11,8,7,0,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238279 : Forces 13 101 12 [2,1,0,6,11,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333649⟩, True.intro⟩, step333650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333651 : Forces 13 101 13 [2,1,0,6,0,8,7,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333652 : Forces 13 101 13 [2,1,12,6,0,8,7,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step333653 : Forces 13 101 13 [2,1,0,6,12,8,7,11,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333654 : Forces 13 101 13 [2,1,0,6,0,8,7,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238280 : Forces 13 101 12 [2,1,0,6,0,8,7,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step333651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333652⟩, True.intro⟩, step333653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333655 : Forces 13 101 13 [2,1,0,6,0,8,7,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step333656 : Forces 13 101 13 [2,1,12,6,0,8,7,0,10,11,5,4] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step333657 : Forces 13 101 13 [2,1,0,6,12,8,7,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step396328 : Forces 13 101 14 [2,1,0,6,0,8,7,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396329 : Forces 13 101 14 [2,1,13,6,0,8,7,12,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396330 : Forces 13 101 14 [2,1,0,6,13,8,7,12,10,11,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step333658 : Forces 13 101 13 [2,1,0,6,0,8,7,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step396328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396329⟩, True.intro⟩, step396330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238281 : Forces 13 101 12 [2,1,0,6,0,8,7,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step333655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333656⟩, True.intro⟩, step333657⟩, True.intro⟩, True.intro⟩, step333658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156611 : Forces 13 101 11 [2,1,0,6,0,8,7,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238278⟩, True.intro⟩, step238279⟩, True.intro⟩, True.intro⟩, step238280⟩, True.intro⟩, step238281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156612 : Forces 13 101 11 [2,1,0,6,0,8,7,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93617 : Forces 13 101 10 [2,1,0,6,0,8,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156608⟩, True.intro⟩, step156609⟩, True.intro⟩, True.intro⟩, step156610⟩, step156611⟩, step156612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45378 : Forces 13 101 9 [2,1,0,6,0,8,7,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93617
  decide +kernel

theorem step156613 : Forces 13 101 11 [2,1,0,6,0,0,7,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156614 : Forces 13 101 11 [2,1,10,6,0,0,7,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step238282 : Forces 13 101 12 [2,1,0,6,10,0,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238283 : Forces 13 101 12 [2,1,11,6,10,0,7,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step333659 : Forces 13 101 13 [2,1,0,6,10,11,7,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333660 : Forces 13 101 13 [2,1,12,6,10,11,7,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step333661 : Forces 13 101 13 [2,1,0,6,10,11,7,8,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step333662 : Forces 13 101 13 [2,1,0,6,10,11,7,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step238284 : Forces 13 101 12 [2,1,0,6,10,11,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step333659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333661⟩, step333662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333663 : Forces 13 101 13 [2,1,0,6,10,0,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333664 : Forces 13 101 13 [2,1,12,6,10,0,7,8,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333665 : Forces 13 101 13 [2,1,0,6,10,12,7,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333666 : Forces 13 101 13 [2,1,0,6,10,0,7,8,11,12,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238285 : Forces 13 101 12 [2,1,0,6,10,0,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333664⟩, True.intro⟩, True.intro⟩, step333665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238286 : Forces 13 101 12 [2,1,0,6,10,0,7,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156615 : Forces 13 101 11 [2,1,0,6,10,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238283⟩, True.intro⟩, True.intro⟩, step238284⟩, True.intro⟩, True.intro⟩, step238285⟩, step238286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238287 : Forces 13 101 12 [2,1,0,6,0,10,7,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238288 : Forces 13 101 12 [2,1,11,6,0,10,7,8,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step238289 : Forces 13 101 12 [2,1,0,6,11,10,7,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333667 : Forces 13 101 13 [2,1,0,6,0,10,7,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333668 : Forces 13 101 13 [2,1,12,6,0,10,7,8,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step396331 : Forces 13 101 14 [2,1,0,6,12,10,7,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396332 : Forces 13 101 14 [2,1,13,6,12,10,7,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step396333 : Forces 13 101 14 [2,1,0,6,12,10,7,8,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step333669 : Forces 13 101 13 [2,1,0,6,12,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step396331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333670 : Forces 13 101 13 [2,1,0,6,0,10,7,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238290 : Forces 13 101 12 [2,1,0,6,0,10,7,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333668⟩, True.intro⟩, step333669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333671 : Forces 13 101 13 [2,1,0,6,0,10,7,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333672 : Forces 13 101 13 [2,1,12,6,0,10,7,8,0,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step396334 : Forces 13 101 14 [2,1,0,6,12,10,7,8,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396335 : Forces 13 101 14 [2,1,13,6,12,10,7,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396336 : Forces 13 101 14 [2,1,0,6,12,10,7,8,13,11,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step333673 : Forces 13 101 13 [2,1,0,6,12,10,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step396334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333674 : Forces 13 101 13 [2,1,0,6,0,10,7,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238291 : Forces 13 101 12 [2,1,0,6,0,10,7,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step333671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333672⟩, True.intro⟩, step333673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156616 : Forces 13 101 11 [2,1,0,6,0,10,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238288⟩, True.intro⟩, step238289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238290⟩, step238291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238292 : Forces 13 101 12 [2,1,0,6,0,0,7,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step238293 : Forces 13 101 12 [2,1,11,6,0,0,7,8,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step333675 : Forces 13 101 13 [2,1,0,6,11,0,7,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333676 : Forces 13 101 13 [2,1,12,6,11,0,7,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step396337 : Forces 13 101 14 [2,1,0,6,11,12,7,8,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396338 : Forces 13 101 14 [2,1,13,6,11,12,7,8,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step396339 : Forces 13 101 14 [2,1,0,6,11,12,7,8,10,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step333677 : Forces 13 101 13 [2,1,0,6,11,12,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step396337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333678 : Forces 13 101 13 [2,1,0,6,11,0,7,8,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238294 : Forces 13 101 12 [2,1,0,6,11,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step333675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333676⟩, True.intro⟩, True.intro⟩, step333677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238295 : Forces 13 101 12 [2,1,0,6,0,11,7,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238296 : Forces 13 101 12 [2,1,0,6,0,0,7,8,10,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step156617 : Forces 13 101 11 [2,1,0,6,0,0,7,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238293⟩, True.intro⟩, step238294⟩, step238295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156618 : Forces 13 101 11 [2,1,0,6,0,0,7,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93618 : Forces 13 101 10 [2,1,0,6,0,0,7,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156614⟩, True.intro⟩, step156615⟩, step156616⟩, True.intro⟩, True.intro⟩, step156617⟩, step156618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45379 : Forces 13 101 9 [2,1,0,6,0,0,7,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93618
  decide +kernel

theorem step156619 : Forces 13 101 11 [2,1,0,6,0,0,7,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step156620 : Forces 13 101 11 [2,1,10,6,0,0,7,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step238297 : Forces 13 101 12 [2,1,0,6,10,0,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238298 : Forces 13 101 12 [2,1,11,6,10,0,7,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333679 : Forces 13 101 13 [2,1,0,6,10,11,7,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333680 : Forces 13 101 13 [2,1,12,6,10,11,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step333681 : Forces 13 101 13 [2,1,0,6,10,11,7,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step333682 : Forces 13 101 13 [2,1,0,6,10,11,7,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step238299 : Forces 13 101 12 [2,1,0,6,10,11,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step333679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333681⟩, True.intro⟩, step333682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333683 : Forces 13 101 13 [2,1,0,6,10,0,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step333684 : Forces 13 101 13 [2,1,12,6,10,0,7,11,8,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333685 : Forces 13 101 13 [2,1,0,6,10,12,7,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step333686 : Forces 13 101 13 [2,1,0,6,10,0,7,11,8,12,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238300 : Forces 13 101 12 [2,1,0,6,10,0,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333684⟩, True.intro⟩, True.intro⟩, step333685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238301 : Forces 13 101 12 [2,1,0,6,10,0,7,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156621 : Forces 13 101 11 [2,1,0,6,10,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238298⟩, True.intro⟩, True.intro⟩, step238299⟩, True.intro⟩, step238300⟩, True.intro⟩, step238301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238302 : Forces 13 101 12 [2,1,0,6,0,10,7,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238303 : Forces 13 101 12 [2,1,11,6,0,10,7,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step238304 : Forces 13 101 12 [2,1,0,6,11,10,7,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333687 : Forces 13 101 13 [2,1,0,6,0,10,7,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333688 : Forces 13 101 13 [2,1,12,6,0,10,7,11,8,0,5,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step333689 : Forces 13 101 13 [2,1,0,6,12,10,7,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333690 : Forces 13 101 13 [2,1,0,6,0,10,7,11,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238305 : Forces 13 101 12 [2,1,0,6,0,10,7,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333688⟩, True.intro⟩, step333689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333691 : Forces 13 101 13 [2,1,0,6,0,10,7,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step333692 : Forces 13 101 13 [2,1,12,6,0,10,7,0,8,11,5,4] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step333693 : Forces 13 101 13 [2,1,0,6,12,10,7,0,8,11,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333694 : Forces 13 101 13 [2,1,0,6,0,10,7,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238306 : Forces 13 101 12 [2,1,0,6,0,10,7,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step333691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333692⟩, True.intro⟩, step333693⟩, True.intro⟩, True.intro⟩, step333694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156622 : Forces 13 101 11 [2,1,0,6,0,10,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238303⟩, True.intro⟩, step238304⟩, True.intro⟩, True.intro⟩, step238305⟩, True.intro⟩, step238306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238307 : Forces 13 101 12 [2,1,0,6,0,0,7,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step238308 : Forces 13 101 12 [2,1,11,6,0,0,7,10,8,0,5,4] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step238309 : Forces 13 101 12 [2,1,0,6,11,0,7,10,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238310 : Forces 13 101 12 [2,1,0,6,0,11,7,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238311 : Forces 13 101 12 [2,1,0,6,0,0,7,10,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step156623 : Forces 13 101 11 [2,1,0,6,0,0,7,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238308⟩, True.intro⟩, step238309⟩, step238310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238312 : Forces 13 101 12 [2,1,0,6,0,0,7,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step238313 : Forces 13 101 12 [2,1,11,6,0,0,7,0,8,10,5,4] [] Required := by
  refine collision 1 4 8 10 18 ?_
  decide +kernel

theorem step333695 : Forces 13 101 13 [2,1,0,6,11,0,7,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333696 : Forces 13 101 13 [2,1,12,6,11,0,7,0,8,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step333697 : Forces 13 101 13 [2,1,0,6,11,12,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step333698 : Forces 13 101 13 [2,1,0,6,11,0,7,12,8,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238314 : Forces 13 101 12 [2,1,0,6,11,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step333695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333696⟩, True.intro⟩, True.intro⟩, step333697⟩, True.intro⟩, step333698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238315 : Forces 13 101 12 [2,1,0,6,0,11,7,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step238316 : Forces 13 101 12 [2,1,0,6,0,0,7,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156624 : Forces 13 101 11 [2,1,0,6,0,0,7,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238313⟩, True.intro⟩, step238314⟩, step238315⟩, True.intro⟩, step238316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93619 : Forces 13 101 10 [2,1,0,6,0,0,7,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156620⟩, True.intro⟩, step156621⟩, step156622⟩, True.intro⟩, step156623⟩, True.intro⟩, step156624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45380 : Forces 13 101 9 [2,1,0,6,0,0,7,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93619
  decide +kernel

theorem step156625 : Forces 13 101 11 [2,1,0,6,0,0,7,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step156626 : Forces 13 101 11 [2,1,10,6,0,0,7,0,0,8,5,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step238317 : Forces 13 101 12 [2,1,0,6,10,0,7,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step238318 : Forces 13 101 12 [2,1,11,6,10,0,7,0,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step333699 : Forces 13 101 13 [2,1,0,6,10,11,7,0,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step333700 : Forces 13 101 13 [2,1,12,6,10,11,7,0,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429197 : Forces 13 101 15 [2,1,0,6,10,11,7,12,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429198 : Forces 13 101 15 [2,1,14,6,10,11,7,12,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429199 : Forces 13 101 15 [2,1,0,6,10,11,7,12,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step396340 : Forces 13 101 14 [2,1,0,6,10,11,7,12,0,8,5,4] [] Required := by
  refine splitGap ?_ step429197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333701 : Forces 13 101 13 [2,1,0,6,10,11,7,12,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396340
  decide +kernel

theorem step429200 : Forces 13 101 15 [2,1,0,6,10,11,7,0,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429201 : Forces 13 101 15 [2,1,14,6,10,11,7,0,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429202 : Forces 13 101 15 [2,1,0,6,10,11,7,14,12,8,5,4] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step396341 : Forces 13 101 14 [2,1,0,6,10,11,7,0,12,8,5,4] [] Required := by
  refine splitGap ?_ step429200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333702 : Forces 13 101 13 [2,1,0,6,10,11,7,0,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396341
  decide +kernel

theorem step238319 : Forces 13 101 12 [2,1,0,6,10,11,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step333699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333701⟩, step333702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333703 : Forces 13 101 13 [2,1,0,6,10,0,7,11,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333704 : Forces 13 101 13 [2,1,12,6,10,0,7,11,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429203 : Forces 13 101 15 [2,1,0,6,10,12,7,11,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429204 : Forces 13 101 15 [2,1,14,6,10,12,7,11,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429205 : Forces 13 101 15 [2,1,0,6,10,12,7,11,14,8,5,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step396342 : Forces 13 101 14 [2,1,0,6,10,12,7,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step429203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333705 : Forces 13 101 13 [2,1,0,6,10,12,7,11,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396342
  decide +kernel

theorem step429206 : Forces 13 101 15 [2,1,0,6,10,0,7,11,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429207 : Forces 13 101 15 [2,1,14,6,10,0,7,11,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429208 : Forces 13 101 15 [2,1,0,6,10,14,7,11,12,8,5,4] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step396343 : Forces 13 101 14 [2,1,0,6,10,0,7,11,12,8,5,4] [] Required := by
  refine splitGap ?_ step429206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429207⟩, True.intro⟩, True.intro⟩, step429208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333706 : Forces 13 101 13 [2,1,0,6,10,0,7,11,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396343
  decide +kernel

theorem step238320 : Forces 13 101 12 [2,1,0,6,10,0,7,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step333703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333704⟩, True.intro⟩, True.intro⟩, step333705⟩, True.intro⟩, True.intro⟩, step333706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333707 : Forces 13 101 13 [2,1,0,6,10,0,7,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333708 : Forces 13 101 13 [2,1,12,6,10,0,7,0,11,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333709 : Forces 13 101 13 [2,1,0,6,10,12,7,0,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step333710 : Forces 13 101 13 [2,1,0,6,10,0,7,12,11,8,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step238321 : Forces 13 101 12 [2,1,0,6,10,0,7,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step333707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333708⟩, True.intro⟩, True.intro⟩, step333709⟩, True.intro⟩, step333710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156627 : Forces 13 101 11 [2,1,0,6,10,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step238317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238318⟩, True.intro⟩, True.intro⟩, step238319⟩, True.intro⟩, step238320⟩, step238321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156628 : Forces 13 101 11 [2,1,0,6,0,10,7,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step156629 : Forces 13 101 11 [2,1,0,6,0,0,7,10,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step238322 : Forces 13 101 12 [2,1,0,6,0,0,7,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step238323 : Forces 13 101 12 [2,1,11,6,0,0,7,0,10,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step238324 : Forces 13 101 12 [2,1,0,6,11,0,7,0,10,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238325 : Forces 13 101 12 [2,1,0,6,0,11,7,0,10,8,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step238326 : Forces 13 101 12 [2,1,0,6,0,0,7,11,10,8,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156630 : Forces 13 101 11 [2,1,0,6,0,0,7,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step238322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238323⟩, True.intro⟩, step238324⟩, step238325⟩, True.intro⟩, step238326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93620 : Forces 13 101 10 [2,1,0,6,0,0,7,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step156625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156626⟩, True.intro⟩, step156627⟩, step156628⟩, True.intro⟩, step156629⟩, step156630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45381 : Forces 13 101 9 [2,1,0,6,0,0,7,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93620
  decide +kernel

theorem step20036 : Forces 13 101 8 [2,1,0,6,0,0,7,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45376⟩, True.intro⟩, step45377⟩, step45378⟩, True.intro⟩, step45379⟩, step45380⟩, step45381⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
