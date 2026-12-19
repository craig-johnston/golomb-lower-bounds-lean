import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46535 : Forces 13 101 9 [3,1,0,0,0,6,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step46536 : Forces 13 101 9 [3,1,8,0,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8caa520e29062278c41862082902),(833,p 0x64c5a8aa6420e21061e48841842082102),(833,p 0x325ad455121071a2108),(834,p 0x18b5932108162108)] ?_
  decide +kernel

theorem step95459 : Forces 13 101 10 [3,1,0,8,0,6,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95460 : Forces 13 101 10 [3,1,9,8,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step95461 : Forces 13 101 10 [3,1,0,8,9,6,5,0,0,7,0,2] [] Required := by
  refine priced 10002 [(357,p 0x19316a32a928388418420a2c518820c2),(714,p 0x19316a32a928388418420a24418820c2),(358,p 0xc98b5194c841c420c24418818c2),(357,p 0xc98b51544841c420c1c318818c2)] ?_
  decide +kernel

theorem step159952 : Forces 13 101 11 [3,1,0,8,0,6,5,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159953 : Forces 13 101 11 [3,1,10,8,0,6,5,9,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159954 : Forces 13 101 11 [3,1,0,8,10,6,5,9,0,7,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159955 : Forces 13 101 11 [3,1,0,8,0,6,5,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step399143 : Forces 13 101 14 [3,1,0,8,0,6,5,9,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399144 : Forces 13 101 14 [3,1,13,8,0,6,5,9,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399145 : Forces 13 101 14 [3,1,0,8,13,6,5,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step399146 : Forces 13 101 14 [3,1,0,8,0,6,5,9,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step340242 : Forces 13 101 13 [3,1,0,8,0,6,5,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step399143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399144⟩, True.intro⟩, step399145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244321 : Forces 13 101 12 [3,1,0,8,0,6,5,9,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step340242
  decide +kernel

theorem step159956 : Forces 13 101 11 [3,1,0,8,0,6,5,9,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step244321
  decide +kernel

theorem step95462 : Forces 13 101 10 [3,1,0,8,0,6,5,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step159952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159953⟩, True.intro⟩, step159954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159955⟩, True.intro⟩, step159956⟩, True.intro⟩
  decide +kernel

theorem step95463 : Forces 13 101 10 [3,1,0,8,0,6,5,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step95464 : Forces 13 101 10 [3,1,0,8,0,6,5,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46537 : Forces 13 101 9 [3,1,0,8,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step95459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95460⟩, True.intro⟩, step95461⟩, True.intro⟩, True.intro⟩, step95462⟩, step95463⟩, True.intro⟩, step95464⟩, True.intro⟩
  decide +kernel

theorem step46538 : Forces 13 101 9 [3,1,0,0,8,6,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(351,p 0x64c5a8cb2620e2d061482913c718838c2),(175,p 0x3262d4655250710830f24418820c2),(176,p 0x19316a2e990838d1c318818c2),(175,p 0x19316a2a890838d1c318818c2),(877,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step95465 : Forces 13 101 10 [3,1,0,0,0,6,5,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95466 : Forces 13 101 10 [3,1,9,0,0,6,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step159957 : Forces 13 101 11 [3,1,0,9,0,6,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159958 : Forces 13 101 11 [3,1,10,9,0,6,5,8,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step159959 : Forces 13 101 11 [3,1,0,9,10,6,5,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step159960 : Forces 13 101 11 [3,1,0,9,0,6,5,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159961 : Forces 13 101 11 [3,1,0,9,0,6,5,8,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95467 : Forces 13 101 10 [3,1,0,9,0,6,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step159957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159958⟩, True.intro⟩, step159959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159960⟩, True.intro⟩, step159961⟩, True.intro⟩
  decide +kernel

theorem step95468 : Forces 13 101 10 [3,1,0,0,9,6,5,8,0,7,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95469 : Forces 13 101 10 [3,1,0,0,0,6,5,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95470 : Forces 13 101 10 [3,1,0,0,0,6,5,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46539 : Forces 13 101 9 [3,1,0,0,0,6,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step95465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95466⟩, step95467⟩, step95468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95469⟩, True.intro⟩, step95470⟩, True.intro⟩
  decide +kernel

theorem step95471 : Forces 13 101 10 [3,1,0,0,0,6,5,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95472 : Forces 13 101 10 [3,1,9,0,0,6,5,0,8,7,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step95473 : Forces 13 101 10 [3,1,0,9,0,6,5,0,8,7,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step95474 : Forces 13 101 10 [3,1,0,0,9,6,5,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step95475 : Forces 13 101 10 [3,1,0,0,0,6,5,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95476 : Forces 13 101 10 [3,1,0,0,0,6,5,0,8,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46540 : Forces 13 101 9 [3,1,0,0,0,6,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step95471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95472⟩, step95473⟩, step95474⟩, True.intro⟩, True.intro⟩, step95475⟩, True.intro⟩, True.intro⟩, step95476⟩, True.intro⟩
  decide +kernel

theorem step95477 : Forces 13 101 10 [3,1,0,0,0,6,5,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step95478 : Forces 13 101 10 [3,1,9,0,0,6,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step340243 : Forces 13 101 13 [3,1,0,9,0,6,5,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step340244 : Forces 13 101 13 [3,1,12,9,0,6,5,0,0,7,8,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step399147 : Forces 13 101 14 [3,1,0,9,12,6,5,0,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step399148 : Forces 13 101 14 [3,1,13,9,12,6,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399149 : Forces 13 101 14 [3,1,0,9,12,6,5,13,0,7,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step430286 : Forces 13 101 15 [3,1,0,9,12,6,5,0,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430287 : Forces 13 101 15 [3,1,14,9,12,6,5,0,13,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430288 : Forces 13 101 15 [3,1,0,9,12,6,5,14,13,7,8,2] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step399150 : Forces 13 101 14 [3,1,0,9,12,6,5,0,13,7,8,2] [] Required := by
  refine splitGap ?_ step430286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340245 : Forces 13 101 13 [3,1,0,9,12,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step399147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399149⟩, step399150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340246 : Forces 13 101 13 [3,1,0,9,0,6,5,12,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step340247 : Forces 13 101 13 [3,1,0,9,0,6,5,0,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step244322 : Forces 13 101 12 [3,1,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step340243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340244⟩, True.intro⟩, step340245⟩, True.intro⟩, True.intro⟩, step340246⟩, step340247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159962 : Forces 13 101 11 [3,1,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step244322
  decide +kernel

theorem step95479 : Forces 13 101 10 [3,1,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159962
  decide +kernel

theorem step95480 : Forces 13 101 10 [3,1,0,0,9,6,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step95481 : Forces 13 101 10 [3,1,0,0,0,6,5,9,0,7,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc94940a49c4a4c44f24418820c2),(417,p 0x2a4a503cb1c318818c2),(1250,p 0x4a523491c318818c2),(2083,p 0x2108)] ?_
  decide +kernel

theorem step95482 : Forces 13 101 10 [3,1,0,0,0,6,5,0,9,7,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46541 : Forces 13 101 9 [3,1,0,0,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step95477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95478⟩, step95479⟩, step95480⟩, True.intro⟩, True.intro⟩, step95481⟩, step95482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20369 : Forces 13 101 8 [3,1,0,0,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46536⟩, step46537⟩, step46538⟩, True.intro⟩, True.intro⟩, step46539⟩, step46540⟩, True.intro⟩, step46541⟩, True.intro⟩
  decide +kernel

theorem step46542 : Forces 13 101 9 [3,1,0,0,0,6,5,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step46543 : Forces 13 101 9 [3,1,8,0,0,6,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159963 : Forces 13 101 11 [3,1,0,8,0,6,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159964 : Forces 13 101 11 [3,1,10,8,0,6,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step340248 : Forces 13 101 13 [3,1,0,8,10,6,5,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step340249 : Forces 13 101 13 [3,1,12,8,10,6,5,0,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step340250 : Forces 13 101 13 [3,1,0,8,10,6,5,12,0,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x195c94a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step399151 : Forces 13 101 14 [3,1,0,8,10,6,5,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399152 : Forces 13 101 14 [3,1,13,8,10,6,5,0,12,0,7,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step399153 : Forces 13 101 14 [3,1,0,8,10,6,5,13,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step430289 : Forces 13 101 15 [3,1,0,8,10,6,5,0,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430290 : Forces 13 101 15 [3,1,14,8,10,6,5,0,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step430291 : Forces 13 101 15 [3,1,0,8,10,6,5,14,12,13,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step399154 : Forces 13 101 14 [3,1,0,8,10,6,5,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step430289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340251 : Forces 13 101 13 [3,1,0,8,10,6,5,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step399151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399153⟩, True.intro⟩, step399154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340252 : Forces 13 101 13 [3,1,0,8,10,6,5,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step244323 : Forces 13 101 12 [3,1,0,8,10,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step340248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340250⟩, step340251⟩, step340252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159965 : Forces 13 101 11 [3,1,0,8,10,6,5,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244323
  decide +kernel

theorem step340253 : Forces 13 101 13 [3,1,0,8,0,6,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step340254 : Forces 13 101 13 [3,1,12,8,0,6,5,10,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step399155 : Forces 13 101 14 [3,1,0,8,12,6,5,10,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399156 : Forces 13 101 14 [3,1,13,8,12,6,5,10,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step399157 : Forces 13 101 14 [3,1,0,8,12,6,5,10,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step399158 : Forces 13 101 14 [3,1,0,8,12,6,5,10,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step340255 : Forces 13 101 13 [3,1,0,8,12,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step399155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399157⟩, step399158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399159 : Forces 13 101 14 [3,1,0,8,0,6,5,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399160 : Forces 13 101 14 [3,1,13,8,0,6,5,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step399161 : Forces 13 101 14 [3,1,0,8,13,6,5,10,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step399162 : Forces 13 101 14 [3,1,0,8,0,6,5,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step340256 : Forces 13 101 13 [3,1,0,8,0,6,5,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step399159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399160⟩, True.intro⟩, step399161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340257 : Forces 13 101 13 [3,1,0,8,0,6,5,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step244324 : Forces 13 101 12 [3,1,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step340253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340254⟩, True.intro⟩, step340255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340256⟩, step340257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159966 : Forces 13 101 11 [3,1,0,8,0,6,5,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244324
  decide +kernel

theorem step340258 : Forces 13 101 13 [3,1,0,8,0,6,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step340259 : Forces 13 101 13 [3,1,12,8,0,6,5,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step399163 : Forces 13 101 14 [3,1,0,8,12,6,5,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399164 : Forces 13 101 14 [3,1,13,8,12,6,5,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step399165 : Forces 13 101 14 [3,1,0,8,12,6,5,13,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step399166 : Forces 13 101 14 [3,1,0,8,12,6,5,0,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step340260 : Forces 13 101 13 [3,1,0,8,12,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step399163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399165⟩, True.intro⟩, step399166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399167 : Forces 13 101 14 [3,1,0,8,0,6,5,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399168 : Forces 13 101 14 [3,1,13,8,0,6,5,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step399169 : Forces 13 101 14 [3,1,0,8,13,6,5,12,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step399170 : Forces 13 101 14 [3,1,0,8,0,6,5,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step340261 : Forces 13 101 13 [3,1,0,8,0,6,5,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step399167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399168⟩, True.intro⟩, step399169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399171 : Forces 13 101 14 [3,1,0,8,0,6,5,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399172 : Forces 13 101 14 [3,1,13,8,0,6,5,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step399173 : Forces 13 101 14 [3,1,0,8,13,6,5,0,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step399174 : Forces 13 101 14 [3,1,0,8,0,6,5,13,10,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step340262 : Forces 13 101 13 [3,1,0,8,0,6,5,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step399171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399172⟩, True.intro⟩, step399173⟩, True.intro⟩, True.intro⟩, step399174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244325 : Forces 13 101 12 [3,1,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step340258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340259⟩, True.intro⟩, step340260⟩, True.intro⟩, True.intro⟩, step340261⟩, True.intro⟩, step340262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159967 : Forces 13 101 11 [3,1,0,8,0,6,5,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244325
  decide +kernel

theorem step340263 : Forces 13 101 13 [3,1,0,8,0,6,5,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step340264 : Forces 13 101 13 [3,1,12,8,0,6,5,0,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step399175 : Forces 13 101 14 [3,1,0,8,12,6,5,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step399176 : Forces 13 101 14 [3,1,13,8,12,6,5,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399177 : Forces 13 101 14 [3,1,0,8,12,6,5,13,0,10,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399178 : Forces 13 101 14 [3,1,0,8,12,6,5,0,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step340265 : Forces 13 101 13 [3,1,0,8,12,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step399175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399177⟩, step399178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340266 : Forces 13 101 13 [3,1,0,8,0,6,5,12,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step399179 : Forces 13 101 14 [3,1,0,8,0,6,5,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399180 : Forces 13 101 14 [3,1,13,8,0,6,5,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399181 : Forces 13 101 14 [3,1,0,8,13,6,5,0,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step430292 : Forces 13 101 15 [3,1,0,8,0,6,5,13,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430293 : Forces 13 101 15 [3,1,14,8,0,6,5,13,12,10,7,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step430294 : Forces 13 101 15 [3,1,0,8,14,6,5,13,12,10,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step399182 : Forces 13 101 14 [3,1,0,8,0,6,5,13,12,10,7,2] [] Required := by
  refine splitGap ?_ step430292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430293⟩, True.intro⟩, step430294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340267 : Forces 13 101 13 [3,1,0,8,0,6,5,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step399179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399180⟩, True.intro⟩, step399181⟩, True.intro⟩, True.intro⟩, step399182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244326 : Forces 13 101 12 [3,1,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step340263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340264⟩, True.intro⟩, step340265⟩, True.intro⟩, True.intro⟩, step340266⟩, step340267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159968 : Forces 13 101 11 [3,1,0,8,0,6,5,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step244326
  decide +kernel

theorem step95483 : Forces 13 101 10 [3,1,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159964⟩, True.intro⟩, step159965⟩, True.intro⟩, True.intro⟩, step159966⟩, step159967⟩, step159968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46544 : Forces 13 101 9 [3,1,0,8,0,6,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95483
  decide +kernel

theorem step159969 : Forces 13 101 11 [3,1,0,0,8,6,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159970 : Forces 13 101 11 [3,1,10,0,8,6,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step340268 : Forces 13 101 13 [3,1,0,10,8,6,5,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step340269 : Forces 13 101 13 [3,1,12,10,8,6,5,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step340270 : Forces 13 101 13 [3,1,0,10,8,6,5,12,0,0,7,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step399183 : Forces 13 101 14 [3,1,0,10,8,6,5,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399184 : Forces 13 101 14 [3,1,13,10,8,6,5,0,12,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step399185 : Forces 13 101 14 [3,1,0,10,8,6,5,13,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step443641 : Forces 13 101 16 [3,1,0,10,8,6,5,0,12,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step443642 : Forces 13 101 16 [3,1,15,10,8,6,5,0,12,13,7,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step443643 : Forces 13 101 16 [3,1,0,10,8,6,5,15,12,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step430295 : Forces 13 101 15 [3,1,0,10,8,6,5,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step443641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399186 : Forces 13 101 14 [3,1,0,10,8,6,5,0,12,13,7,2] [] Required := by
  refine advance 4 6 ?_ step430295
  decide +kernel

theorem step340271 : Forces 13 101 13 [3,1,0,10,8,6,5,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step399183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399185⟩, True.intro⟩, step399186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340272 : Forces 13 101 13 [3,1,0,10,8,6,5,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step244327 : Forces 13 101 12 [3,1,0,10,8,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step340268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340270⟩, step340271⟩, step340272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159971 : Forces 13 101 11 [3,1,0,10,8,6,5,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244327
  decide +kernel

theorem step159972 : Forces 13 101 11 [3,1,0,0,8,6,5,10,0,0,7,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step340273 : Forces 13 101 13 [3,1,0,0,8,6,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step340274 : Forces 13 101 13 [3,1,12,0,8,6,5,0,10,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x529444841c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step399187 : Forces 13 101 14 [3,1,0,12,8,6,5,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399188 : Forces 13 101 14 [3,1,13,12,8,6,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step399189 : Forces 13 101 14 [3,1,0,12,8,6,5,13,10,0,7,2] [] Required := by
  refine priced 10005 [(444,p 0x326292314818a38c518528a3c718838c2),(223,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step399190 : Forces 13 101 14 [3,1,0,12,8,6,5,0,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step340275 : Forces 13 101 13 [3,1,0,12,8,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step399187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399189⟩, True.intro⟩, step399190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399191 : Forces 13 101 14 [3,1,0,0,8,6,5,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399192 : Forces 13 101 14 [3,1,13,0,8,6,5,12,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399193 : Forces 13 101 14 [3,1,0,13,8,6,5,12,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step399194 : Forces 13 101 14 [3,1,0,0,8,6,5,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step340276 : Forces 13 101 13 [3,1,0,0,8,6,5,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step399191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399192⟩, step399193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340277 : Forces 13 101 13 [3,1,0,0,8,6,5,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step244328 : Forces 13 101 12 [3,1,0,0,8,6,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step340273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340274⟩, step340275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340276⟩, True.intro⟩, step340277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159973 : Forces 13 101 11 [3,1,0,0,8,6,5,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244328
  decide +kernel

theorem step159974 : Forces 13 101 11 [3,1,0,0,8,6,5,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step95484 : Forces 13 101 10 [3,1,0,0,8,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159970⟩, step159971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159972⟩, step159973⟩, step159974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46545 : Forces 13 101 9 [3,1,0,0,8,6,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95484
  decide +kernel

theorem step159975 : Forces 13 101 11 [3,1,0,0,0,6,5,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step159976 : Forces 13 101 11 [3,1,10,0,0,6,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step340278 : Forces 13 101 13 [3,1,0,10,0,6,5,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step340279 : Forces 13 101 13 [3,1,12,10,0,6,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340280 : Forces 13 101 13 [3,1,0,10,12,6,5,8,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x32a92940949c4a4c24418820c2),(1,p 0xca64a501c318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step430296 : Forces 13 101 15 [3,1,0,10,0,6,5,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step430297 : Forces 13 101 15 [3,1,14,10,0,6,5,8,12,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step430298 : Forces 13 101 15 [3,1,0,10,14,6,5,8,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step443644 : Forces 13 101 16 [3,1,0,10,0,6,5,8,12,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443645 : Forces 13 101 16 [3,1,15,10,0,6,5,8,12,14,7,2] [] Required := by
  refine collision 1 4 8 10 26 ?_
  decide +kernel

theorem step443646 : Forces 13 101 16 [3,1,0,10,15,6,5,8,12,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step430299 : Forces 13 101 15 [3,1,0,10,0,6,5,8,12,14,7,2] [] Required := by
  refine splitGap ?_ step443644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443645⟩, True.intro⟩, step443646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399195 : Forces 13 101 14 [3,1,0,10,0,6,5,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step430296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430297⟩, True.intro⟩, step430298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340281 : Forces 13 101 13 [3,1,0,10,0,6,5,8,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step399195
  decide +kernel

theorem step340282 : Forces 13 101 13 [3,1,0,10,0,6,5,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step244329 : Forces 13 101 12 [3,1,0,10,0,6,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step340278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340279⟩, True.intro⟩, step340280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340281⟩, step340282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159977 : Forces 13 101 11 [3,1,0,10,0,6,5,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244329
  decide +kernel

theorem step159978 : Forces 13 101 11 [3,1,0,0,10,6,5,8,0,0,7,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step159979 : Forces 13 101 11 [3,1,0,0,0,6,5,8,10,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step159980 : Forces 13 101 11 [3,1,0,0,0,6,5,8,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95485 : Forces 13 101 10 [3,1,0,0,0,6,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step159975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159976⟩, step159977⟩, step159978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159979⟩, step159980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46546 : Forces 13 101 9 [3,1,0,0,0,6,5,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95485
  decide +kernel

theorem step159981 : Forces 13 101 11 [3,1,0,0,0,6,5,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step159982 : Forces 13 101 11 [3,1,10,0,0,6,5,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step340283 : Forces 13 101 13 [3,1,0,10,0,6,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step340284 : Forces 13 101 13 [3,1,12,10,0,6,5,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step399196 : Forces 13 101 14 [3,1,0,10,12,6,5,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399197 : Forces 13 101 14 [3,1,13,10,12,6,5,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step399198 : Forces 13 101 14 [3,1,0,10,12,6,5,13,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399199 : Forces 13 101 14 [3,1,0,10,12,6,5,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step340285 : Forces 13 101 13 [3,1,0,10,12,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step399196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399198⟩, True.intro⟩, step399199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399200 : Forces 13 101 14 [3,1,0,10,0,6,5,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399201 : Forces 13 101 14 [3,1,13,10,0,6,5,12,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399202 : Forces 13 101 14 [3,1,0,10,13,6,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399203 : Forces 13 101 14 [3,1,0,10,0,6,5,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step340286 : Forces 13 101 13 [3,1,0,10,0,6,5,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step399200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399201⟩, True.intro⟩, step399202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399204 : Forces 13 101 14 [3,1,0,10,0,6,5,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399205 : Forces 13 101 14 [3,1,13,10,0,6,5,0,8,12,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step399206 : Forces 13 101 14 [3,1,0,10,13,6,5,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step399207 : Forces 13 101 14 [3,1,0,10,0,6,5,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340287 : Forces 13 101 13 [3,1,0,10,0,6,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step399204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399205⟩, True.intro⟩, step399206⟩, True.intro⟩, True.intro⟩, step399207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244330 : Forces 13 101 12 [3,1,0,10,0,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step340283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340284⟩, True.intro⟩, step340285⟩, True.intro⟩, True.intro⟩, step340286⟩, True.intro⟩, step340287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159983 : Forces 13 101 11 [3,1,0,10,0,6,5,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244330
  decide +kernel

theorem step340288 : Forces 13 101 13 [3,1,0,0,10,6,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step340289 : Forces 13 101 13 [3,1,12,0,10,6,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step399208 : Forces 13 101 14 [3,1,0,12,10,6,5,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step443647 : Forces 13 101 16 [3,1,13,12,10,6,5,0,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443648 : Forces 13 101 16 [3,1,13,12,10,6,5,15,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step443649 : Forces 13 101 16 [3,1,13,12,10,6,5,0,8,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step430300 : Forces 13 101 15 [3,1,13,12,10,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step443647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443648⟩, True.intro⟩, step443649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399209 : Forces 13 101 14 [3,1,13,12,10,6,5,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step430300
  decide +kernel

theorem step399210 : Forces 13 101 14 [3,1,0,12,10,6,5,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step399211 : Forces 13 101 14 [3,1,0,12,10,6,5,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step340290 : Forces 13 101 13 [3,1,0,12,10,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step399208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399210⟩, True.intro⟩, step399211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399212 : Forces 13 101 14 [3,1,0,0,10,6,5,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399213 : Forces 13 101 14 [3,1,13,0,10,6,5,12,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399214 : Forces 13 101 14 [3,1,0,13,10,6,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399215 : Forces 13 101 14 [3,1,0,0,10,6,5,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step340291 : Forces 13 101 13 [3,1,0,0,10,6,5,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step399212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399213⟩, step399214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340292 : Forces 13 101 13 [3,1,0,0,10,6,5,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step244331 : Forces 13 101 12 [3,1,0,0,10,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step340288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340289⟩, step340290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340291⟩, True.intro⟩, step340292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159984 : Forces 13 101 11 [3,1,0,0,10,6,5,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step244331
  decide +kernel

theorem step159985 : Forces 13 101 11 [3,1,0,0,0,6,5,10,8,0,7,2] [] Required := by
  refine priced 9999 [(741,p 0x64c524529044f24418820c2),(370,p 0x64c524529044d24418820c2),(370,p 0x325a923cd24418820c2),(371,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step340293 : Forces 13 101 13 [3,1,0,0,0,6,5,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step340294 : Forces 13 101 13 [3,1,12,0,0,6,5,0,8,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x1121071a2108)] ?_
  decide +kernel

theorem step399216 : Forces 13 101 14 [3,1,0,12,0,6,5,0,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399217 : Forces 13 101 14 [3,1,13,12,0,6,5,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399218 : Forces 13 101 14 [3,1,0,12,13,6,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step399219 : Forces 13 101 14 [3,1,0,12,0,6,5,13,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step340295 : Forces 13 101 13 [3,1,0,12,0,6,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step399216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399217⟩, True.intro⟩, step399218⟩, True.intro⟩, True.intro⟩, step399219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340296 : Forces 13 101 13 [3,1,0,0,12,6,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step340297 : Forces 13 101 13 [3,1,0,0,0,6,5,12,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244332 : Forces 13 101 12 [3,1,0,0,0,6,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step340293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340294⟩, step340295⟩, step340296⟩, True.intro⟩, True.intro⟩, step340297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159986 : Forces 13 101 11 [3,1,0,0,0,6,5,0,8,10,7,2] [] Required := by
  refine advance 5 7 ?_ step244332
  decide +kernel

theorem step95486 : Forces 13 101 10 [3,1,0,0,0,6,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step159981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159982⟩, step159983⟩, step159984⟩, True.intro⟩, True.intro⟩, step159985⟩, True.intro⟩, step159986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46547 : Forces 13 101 9 [3,1,0,0,0,6,5,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95486
  decide +kernel

theorem step159987 : Forces 13 101 11 [3,1,0,0,0,6,5,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step159988 : Forces 13 101 11 [3,1,10,0,0,6,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step340298 : Forces 13 101 13 [3,1,0,10,0,6,5,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step340299 : Forces 13 101 13 [3,1,12,10,0,6,5,0,0,8,7,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step399220 : Forces 13 101 14 [3,1,0,10,12,6,5,0,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step399221 : Forces 13 101 14 [3,1,13,10,12,6,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399222 : Forces 13 101 14 [3,1,0,10,12,6,5,13,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399223 : Forces 13 101 14 [3,1,0,10,12,6,5,0,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step340300 : Forces 13 101 13 [3,1,0,10,12,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step399220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399222⟩, step399223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340301 : Forces 13 101 13 [3,1,0,10,0,6,5,12,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step399224 : Forces 13 101 14 [3,1,0,10,0,6,5,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399225 : Forces 13 101 14 [3,1,13,10,0,6,5,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399226 : Forces 13 101 14 [3,1,0,10,13,6,5,0,12,8,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430301 : Forces 13 101 15 [3,1,0,10,0,6,5,13,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430302 : Forces 13 101 15 [3,1,14,10,0,6,5,13,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430303 : Forces 13 101 15 [3,1,0,10,14,6,5,13,12,8,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step399227 : Forces 13 101 14 [3,1,0,10,0,6,5,13,12,8,7,2] [] Required := by
  refine splitGap ?_ step430301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430302⟩, True.intro⟩, step430303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340302 : Forces 13 101 13 [3,1,0,10,0,6,5,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step399224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399225⟩, True.intro⟩, step399226⟩, True.intro⟩, True.intro⟩, step399227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244333 : Forces 13 101 12 [3,1,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step340298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340299⟩, True.intro⟩, step340300⟩, True.intro⟩, True.intro⟩, step340301⟩, step340302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159989 : Forces 13 101 11 [3,1,0,10,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step244333
  decide +kernel

theorem step159990 : Forces 13 101 11 [3,1,0,0,10,6,5,0,0,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x551210710830b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step159991 : Forces 13 101 11 [3,1,0,0,0,6,5,10,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step340303 : Forces 13 101 13 [3,1,0,0,0,6,5,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step340304 : Forces 13 101 13 [3,1,12,0,0,6,5,0,10,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x1121071a2108)] ?_
  decide +kernel

theorem step399228 : Forces 13 101 14 [3,1,0,12,0,6,5,0,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step399229 : Forces 13 101 14 [3,1,13,12,0,6,5,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399230 : Forces 13 101 14 [3,1,0,12,13,6,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step399231 : Forces 13 101 14 [3,1,0,12,0,6,5,13,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step340305 : Forces 13 101 13 [3,1,0,12,0,6,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step399228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399229⟩, True.intro⟩, step399230⟩, True.intro⟩, True.intro⟩, step399231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340306 : Forces 13 101 13 [3,1,0,0,12,6,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step340307 : Forces 13 101 13 [3,1,0,0,0,6,5,12,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244334 : Forces 13 101 12 [3,1,0,0,0,6,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step340303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340304⟩, step340305⟩, step340306⟩, True.intro⟩, True.intro⟩, step340307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159992 : Forces 13 101 11 [3,1,0,0,0,6,5,0,10,8,7,2] [] Required := by
  refine advance 5 7 ?_ step244334
  decide +kernel

theorem step95487 : Forces 13 101 10 [3,1,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step159987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159988⟩, step159989⟩, step159990⟩, True.intro⟩, True.intro⟩, step159991⟩, step159992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46548 : Forces 13 101 9 [3,1,0,0,0,6,5,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95487
  decide +kernel

theorem step20370 : Forces 13 101 8 [3,1,0,0,0,6,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46543⟩, step46544⟩, step46545⟩, True.intro⟩, True.intro⟩, step46546⟩, step46547⟩, step46548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20371 : Forces 13 101 8 [3,1,0,0,0,0,5,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step20372 : Forces 13 101 8 [3,1,7,0,0,0,5,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

end Pure13L101
