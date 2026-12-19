import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150306 : Forces 13 101 11 [1,6,0,0,0,4,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step229447 : Forces 13 101 12 [1,6,10,0,0,4,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step390484 : Forces 13 101 14 [1,6,10,11,0,4,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390485 : Forces 13 101 14 [1,6,10,11,13,4,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step390486 : Forces 13 101 14 [1,6,10,11,0,4,8,13,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step390487 : Forces 13 101 14 [1,6,10,11,0,4,8,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323174 : Forces 13 101 13 [1,6,10,11,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390485⟩, True.intro⟩, True.intro⟩, step390486⟩, True.intro⟩, step390487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229448 : Forces 13 101 12 [1,6,10,11,0,4,8,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323174
  decide +kernel

theorem step390488 : Forces 13 101 14 [1,6,10,0,11,4,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390489 : Forces 13 101 14 [1,6,10,13,11,4,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step426171 : Forces 13 101 15 [1,6,10,0,11,4,8,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426172 : Forces 13 101 15 [1,6,10,14,11,4,8,13,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step426173 : Forces 13 101 15 [1,6,10,0,11,4,8,13,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390490 : Forces 13 101 14 [1,6,10,0,11,4,8,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step426171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390491 : Forces 13 101 14 [1,6,10,0,11,4,8,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323175 : Forces 13 101 13 [1,6,10,0,11,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390490⟩, True.intro⟩, step390491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229449 : Forces 13 101 12 [1,6,10,0,11,4,8,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323175
  decide +kernel

theorem step390492 : Forces 13 101 14 [1,6,10,0,0,4,8,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390493 : Forces 13 101 14 [1,6,10,13,0,4,8,11,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step390494 : Forces 13 101 14 [1,6,10,0,13,4,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step390495 : Forces 13 101 14 [1,6,10,0,0,4,8,11,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323176 : Forces 13 101 13 [1,6,10,0,0,4,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390493⟩, step390494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229450 : Forces 13 101 12 [1,6,10,0,0,4,8,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323176
  decide +kernel

theorem step229451 : Forces 13 101 12 [1,6,10,0,0,4,8,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150307 : Forces 13 101 11 [1,6,10,0,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229448⟩, step229449⟩, True.intro⟩, True.intro⟩, step229450⟩, True.intro⟩, step229451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229452 : Forces 13 101 12 [1,6,0,10,0,4,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step390496 : Forces 13 101 14 [1,6,11,10,0,4,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390497 : Forces 13 101 14 [1,6,11,10,13,4,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step390498 : Forces 13 101 14 [1,6,11,10,0,4,8,13,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step390499 : Forces 13 101 14 [1,6,11,10,0,4,8,0,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323177 : Forces 13 101 13 [1,6,11,10,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390497⟩, True.intro⟩, True.intro⟩, step390498⟩, True.intro⟩, step390499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229453 : Forces 13 101 12 [1,6,11,10,0,4,8,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323177
  decide +kernel

theorem step390500 : Forces 13 101 14 [1,6,0,10,11,4,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390501 : Forces 13 101 14 [1,6,13,10,11,4,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step390502 : Forces 13 101 14 [1,6,0,10,11,4,8,13,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step390503 : Forces 13 101 14 [1,6,0,10,11,4,8,0,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step323178 : Forces 13 101 13 [1,6,0,10,11,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390502⟩, True.intro⟩, step390503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229454 : Forces 13 101 12 [1,6,0,10,11,4,8,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323178
  decide +kernel

theorem step390504 : Forces 13 101 14 [1,6,0,10,0,4,8,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390505 : Forces 13 101 14 [1,6,13,10,0,4,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390506 : Forces 13 101 14 [1,6,0,10,13,4,8,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step426174 : Forces 13 101 15 [1,6,0,10,0,4,8,11,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426175 : Forces 13 101 15 [1,6,14,10,0,4,8,11,9,13,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426176 : Forces 13 101 15 [1,6,0,10,14,4,8,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step390507 : Forces 13 101 14 [1,6,0,10,0,4,8,11,9,13,3,2] [] Required := by
  refine splitGap ?_ step426174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426175⟩, True.intro⟩, step426176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323179 : Forces 13 101 13 [1,6,0,10,0,4,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390505⟩, True.intro⟩, step390506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229455 : Forces 13 101 12 [1,6,0,10,0,4,8,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323179
  decide +kernel

theorem step390508 : Forces 13 101 14 [1,6,0,10,0,4,8,0,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step390509 : Forces 13 101 14 [1,6,13,10,0,4,8,0,9,11,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step390510 : Forces 13 101 14 [1,6,0,10,13,4,8,0,9,11,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step390511 : Forces 13 101 14 [1,6,0,10,0,4,8,13,9,11,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step323180 : Forces 13 101 13 [1,6,0,10,0,4,8,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step390508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390509⟩, True.intro⟩, step390510⟩, True.intro⟩, True.intro⟩, step390511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229456 : Forces 13 101 12 [1,6,0,10,0,4,8,0,9,11,3,2] [] Required := by
  refine advance 5 7 ?_ step323180
  decide +kernel

theorem step150308 : Forces 13 101 11 [1,6,0,10,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229453⟩, True.intro⟩, step229454⟩, True.intro⟩, True.intro⟩, step229455⟩, True.intro⟩, step229456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229457 : Forces 13 101 12 [1,6,0,0,10,4,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step390512 : Forces 13 101 14 [1,6,11,0,10,4,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442224 : Forces 13 101 16 [1,6,11,13,10,4,8,0,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442225 : Forces 13 101 16 [1,6,11,13,10,4,8,15,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step442226 : Forces 13 101 16 [1,6,11,13,10,4,8,0,9,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426177 : Forces 13 101 15 [1,6,11,13,10,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step442224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442225⟩, True.intro⟩, step442226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390513 : Forces 13 101 14 [1,6,11,13,10,4,8,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426177
  decide +kernel

theorem step390514 : Forces 13 101 14 [1,6,11,0,10,4,8,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390515 : Forces 13 101 14 [1,6,11,0,10,4,8,0,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323181 : Forces 13 101 13 [1,6,11,0,10,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390514⟩, True.intro⟩, step390515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229458 : Forces 13 101 12 [1,6,11,0,10,4,8,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323181
  decide +kernel

theorem step390516 : Forces 13 101 14 [1,6,0,11,10,4,8,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step442227 : Forces 13 101 16 [1,6,13,11,10,4,8,0,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442228 : Forces 13 101 16 [1,6,13,11,10,4,8,15,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step442229 : Forces 13 101 16 [1,6,13,11,10,4,8,0,9,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step426178 : Forces 13 101 15 [1,6,13,11,10,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step442227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442228⟩, True.intro⟩, step442229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390517 : Forces 13 101 14 [1,6,13,11,10,4,8,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426178
  decide +kernel

theorem step390518 : Forces 13 101 14 [1,6,0,11,10,4,8,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390519 : Forces 13 101 14 [1,6,0,11,10,4,8,0,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step323182 : Forces 13 101 13 [1,6,0,11,10,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390518⟩, True.intro⟩, step390519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229459 : Forces 13 101 12 [1,6,0,11,10,4,8,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323182
  decide +kernel

theorem step390520 : Forces 13 101 14 [1,6,0,0,10,4,8,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390521 : Forces 13 101 14 [1,6,13,0,10,4,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390522 : Forces 13 101 14 [1,6,0,13,10,4,8,11,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step390523 : Forces 13 101 14 [1,6,0,0,10,4,8,11,9,13,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step323183 : Forces 13 101 13 [1,6,0,0,10,4,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390521⟩, step390522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229460 : Forces 13 101 12 [1,6,0,0,10,4,8,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323183
  decide +kernel

theorem step229461 : Forces 13 101 12 [1,6,0,0,10,4,8,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150309 : Forces 13 101 11 [1,6,0,0,10,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229458⟩, step229459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229460⟩, True.intro⟩, step229461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229462 : Forces 13 101 12 [1,6,0,0,0,4,8,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step229463 : Forces 13 101 12 [1,6,11,0,0,4,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step390524 : Forces 13 101 14 [1,6,0,11,0,4,8,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390525 : Forces 13 101 14 [1,6,13,11,0,4,8,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step426179 : Forces 13 101 15 [1,6,0,11,13,4,8,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426180 : Forces 13 101 15 [1,6,14,11,13,4,8,10,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step426181 : Forces 13 101 15 [1,6,0,11,13,4,8,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390526 : Forces 13 101 14 [1,6,0,11,13,4,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step426179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390527 : Forces 13 101 14 [1,6,0,11,0,4,8,10,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323184 : Forces 13 101 13 [1,6,0,11,0,4,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390525⟩, True.intro⟩, step390526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229464 : Forces 13 101 12 [1,6,0,11,0,4,8,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323184
  decide +kernel

theorem step390528 : Forces 13 101 14 [1,6,0,0,11,4,8,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390529 : Forces 13 101 14 [1,6,13,0,11,4,8,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step426182 : Forces 13 101 15 [1,6,0,13,11,4,8,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426183 : Forces 13 101 15 [1,6,14,13,11,4,8,10,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step426184 : Forces 13 101 15 [1,6,0,13,11,4,8,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390530 : Forces 13 101 14 [1,6,0,13,11,4,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step426182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390531 : Forces 13 101 14 [1,6,0,0,11,4,8,10,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323185 : Forces 13 101 13 [1,6,0,0,11,4,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390529⟩, step390530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229465 : Forces 13 101 12 [1,6,0,0,11,4,8,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323185
  decide +kernel

theorem step229466 : Forces 13 101 12 [1,6,0,0,0,4,8,10,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step150310 : Forces 13 101 11 [1,6,0,0,0,4,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step229462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229463⟩, step229464⟩, step229465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150311 : Forces 13 101 11 [1,6,0,0,0,4,8,0,9,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step88045 : Forces 13 101 10 [1,6,0,0,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150307⟩, step150308⟩, step150309⟩, True.intro⟩, True.intro⟩, step150310⟩, True.intro⟩, step150311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88046 : Forces 13 101 10 [1,6,0,0,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step88047 : Forces 13 101 10 [1,6,0,0,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150312 : Forces 13 101 11 [1,6,9,0,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step229467 : Forces 13 101 12 [1,6,9,10,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229468 : Forces 13 101 12 [1,6,9,10,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229469 : Forces 13 101 12 [1,6,9,10,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step229470 : Forces 13 101 12 [1,6,9,10,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229471 : Forces 13 101 12 [1,6,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150313 : Forces 13 101 11 [1,6,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229468⟩, True.intro⟩, step229469⟩, True.intro⟩, step229470⟩, step229471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229472 : Forces 13 101 12 [1,6,9,0,10,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step323186 : Forces 13 101 13 [1,6,9,11,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323187 : Forces 13 101 13 [1,6,9,11,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step323188 : Forces 13 101 13 [1,6,9,11,10,4,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323189 : Forces 13 101 13 [1,6,9,11,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229473 : Forces 13 101 12 [1,6,9,11,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323187⟩, True.intro⟩, step323188⟩, step323189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229474 : Forces 13 101 12 [1,6,9,0,10,4,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step323190 : Forces 13 101 13 [1,6,9,0,10,4,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390532 : Forces 13 101 14 [1,6,9,12,10,4,0,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390533 : Forces 13 101 14 [1,6,9,12,10,4,13,8,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step390534 : Forces 13 101 14 [1,6,9,12,10,4,0,8,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323191 : Forces 13 101 13 [1,6,9,12,10,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step390532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390533⟩, True.intro⟩, True.intro⟩, step390534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323192 : Forces 13 101 13 [1,6,9,0,10,4,12,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step323193 : Forces 13 101 13 [1,6,9,0,10,4,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229475 : Forces 13 101 12 [1,6,9,0,10,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323191⟩, True.intro⟩, True.intro⟩, step323192⟩, True.intro⟩, True.intro⟩, step323193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229476 : Forces 13 101 12 [1,6,9,0,10,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150314 : Forces 13 101 11 [1,6,9,0,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229473⟩, True.intro⟩, True.intro⟩, step229474⟩, True.intro⟩, step229475⟩, step229476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229477 : Forces 13 101 12 [1,6,9,0,0,4,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step323194 : Forces 13 101 13 [1,6,9,11,0,4,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step323195 : Forces 13 101 13 [1,6,9,11,12,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step323196 : Forces 13 101 13 [1,6,9,11,0,4,10,8,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323197 : Forces 13 101 13 [1,6,9,11,0,4,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229478 : Forces 13 101 12 [1,6,9,11,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323196⟩, step323197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229479 : Forces 13 101 12 [1,6,9,0,11,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step323198 : Forces 13 101 13 [1,6,9,0,0,4,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390535 : Forces 13 101 14 [1,6,9,12,0,4,10,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step390536 : Forces 13 101 14 [1,6,9,12,13,4,10,8,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step390537 : Forces 13 101 14 [1,6,9,12,0,4,10,8,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323199 : Forces 13 101 13 [1,6,9,12,0,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step390535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323200 : Forces 13 101 13 [1,6,9,0,12,4,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step323201 : Forces 13 101 13 [1,6,9,0,0,4,10,8,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229480 : Forces 13 101 12 [1,6,9,0,0,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323199⟩, step323200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229481 : Forces 13 101 12 [1,6,9,0,0,4,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150315 : Forces 13 101 11 [1,6,9,0,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229478⟩, step229479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229480⟩, step229481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229482 : Forces 13 101 12 [1,6,9,0,0,4,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step323202 : Forces 13 101 13 [1,6,9,11,0,4,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323203 : Forces 13 101 13 [1,6,9,11,12,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step323204 : Forces 13 101 13 [1,6,9,11,0,4,12,8,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step323205 : Forces 13 101 13 [1,6,9,11,0,4,0,8,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229483 : Forces 13 101 12 [1,6,9,11,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323203⟩, True.intro⟩, step323204⟩, True.intro⟩, True.intro⟩, step323205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229484 : Forces 13 101 12 [1,6,9,0,11,4,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229485 : Forces 13 101 12 [1,6,9,0,0,4,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step229486 : Forces 13 101 12 [1,6,9,0,0,4,0,8,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150316 : Forces 13 101 11 [1,6,9,0,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step229482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229483⟩, step229484⟩, True.intro⟩, step229485⟩, True.intro⟩, True.intro⟩, step229486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150317 : Forces 13 101 11 [1,6,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88048 : Forces 13 101 10 [1,6,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step150312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150313⟩, step150314⟩, True.intro⟩, step150315⟩, True.intro⟩, step150316⟩, step150317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150318 : Forces 13 101 11 [1,6,0,9,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229487 : Forces 13 101 12 [1,6,10,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step323206 : Forces 13 101 13 [1,6,10,9,11,4,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323207 : Forces 13 101 13 [1,6,10,9,11,4,12,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step323208 : Forces 13 101 13 [1,6,10,9,11,4,0,8,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323209 : Forces 13 101 13 [1,6,10,9,11,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229488 : Forces 13 101 12 [1,6,10,9,11,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323207⟩, True.intro⟩, step323208⟩, step323209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229489 : Forces 13 101 12 [1,6,10,9,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step229490 : Forces 13 101 12 [1,6,10,9,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229491 : Forces 13 101 12 [1,6,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150319 : Forces 13 101 11 [1,6,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229488⟩, True.intro⟩, step229489⟩, True.intro⟩, step229490⟩, step229491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229492 : Forces 13 101 12 [1,6,0,9,10,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323210 : Forces 13 101 13 [1,6,11,9,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323211 : Forces 13 101 13 [1,6,11,9,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step323212 : Forces 13 101 13 [1,6,11,9,10,4,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323213 : Forces 13 101 13 [1,6,11,9,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229493 : Forces 13 101 12 [1,6,11,9,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323211⟩, True.intro⟩, step323212⟩, step323213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229494 : Forces 13 101 12 [1,6,0,9,10,4,11,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step229495 : Forces 13 101 12 [1,6,0,9,10,4,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step229496 : Forces 13 101 12 [1,6,0,9,10,4,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150320 : Forces 13 101 11 [1,6,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229494⟩, True.intro⟩, step229495⟩, step229496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229497 : Forces 13 101 12 [1,6,0,9,0,4,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229498 : Forces 13 101 12 [1,6,11,9,0,4,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step323214 : Forces 13 101 13 [1,6,0,9,11,4,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323215 : Forces 13 101 13 [1,6,12,9,11,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step323216 : Forces 13 101 13 [1,6,0,9,11,4,10,8,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323217 : Forces 13 101 13 [1,6,0,9,11,4,10,8,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229499 : Forces 13 101 12 [1,6,0,9,11,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323216⟩, step323217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323218 : Forces 13 101 13 [1,6,0,9,0,4,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323219 : Forces 13 101 13 [1,6,12,9,0,4,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step390538 : Forces 13 101 14 [1,6,0,9,12,4,10,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390539 : Forces 13 101 14 [1,6,13,9,12,4,10,8,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390540 : Forces 13 101 14 [1,6,0,9,12,4,10,8,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323220 : Forces 13 101 13 [1,6,0,9,12,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step390538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390541 : Forces 13 101 14 [1,6,0,9,0,4,10,8,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step390542 : Forces 13 101 14 [1,6,13,9,0,4,10,8,11,12,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step390543 : Forces 13 101 14 [1,6,0,9,13,4,10,8,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step323221 : Forces 13 101 13 [1,6,0,9,0,4,10,8,11,12,3,2] [] Required := by
  refine splitGap ?_ step390541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390542⟩, True.intro⟩, step390543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229500 : Forces 13 101 12 [1,6,0,9,0,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323219⟩, True.intro⟩, step323220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229501 : Forces 13 101 12 [1,6,0,9,0,4,10,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150321 : Forces 13 101 11 [1,6,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229498⟩, True.intro⟩, step229499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229500⟩, step229501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229502 : Forces 13 101 12 [1,6,0,9,0,4,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229503 : Forces 13 101 12 [1,6,11,9,0,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step323222 : Forces 13 101 13 [1,6,0,9,11,4,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323223 : Forces 13 101 13 [1,6,12,9,11,4,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323224 : Forces 13 101 13 [1,6,0,9,11,4,12,8,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step323225 : Forces 13 101 13 [1,6,0,9,11,4,0,8,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229504 : Forces 13 101 12 [1,6,0,9,11,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323224⟩, True.intro⟩, True.intro⟩, step323225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323226 : Forces 13 101 13 [1,6,0,9,0,4,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323227 : Forces 13 101 13 [1,6,12,9,0,4,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step390544 : Forces 13 101 14 [1,6,0,9,12,4,11,8,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390545 : Forces 13 101 14 [1,6,13,9,12,4,11,8,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step390546 : Forces 13 101 14 [1,6,0,9,12,4,11,8,10,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323228 : Forces 13 101 13 [1,6,0,9,12,4,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step390544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323229 : Forces 13 101 13 [1,6,0,9,0,4,11,8,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229505 : Forces 13 101 12 [1,6,0,9,0,4,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323227⟩, True.intro⟩, step323228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323230 : Forces 13 101 13 [1,6,0,9,0,4,0,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323231 : Forces 13 101 13 [1,6,12,9,0,4,0,8,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step323232 : Forces 13 101 13 [1,6,0,9,12,4,0,8,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323233 : Forces 13 101 13 [1,6,0,9,0,4,12,8,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229506 : Forces 13 101 12 [1,6,0,9,0,4,0,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step323230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323231⟩, True.intro⟩, step323232⟩, True.intro⟩, step323233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150322 : Forces 13 101 11 [1,6,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step229502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229503⟩, True.intro⟩, step229504⟩, True.intro⟩, step229505⟩, True.intro⟩, True.intro⟩, step229506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229507 : Forces 13 101 12 [1,6,0,9,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323234 : Forces 13 101 13 [1,6,11,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426185 : Forces 13 101 15 [1,6,11,9,12,4,0,8,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step426186 : Forces 13 101 15 [1,6,11,9,12,4,14,8,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step426187 : Forces 13 101 15 [1,6,11,9,12,4,0,8,14,10,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step390547 : Forces 13 101 14 [1,6,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step426185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426186⟩, True.intro⟩, step426187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323235 : Forces 13 101 13 [1,6,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390547
  decide +kernel

theorem step323236 : Forces 13 101 13 [1,6,11,9,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step323237 : Forces 13 101 13 [1,6,11,9,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step229508 : Forces 13 101 12 [1,6,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step323234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323235⟩, True.intro⟩, step323236⟩, True.intro⟩, step323237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229509 : Forces 13 101 12 [1,6,0,9,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229510 : Forces 13 101 12 [1,6,0,9,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323238 : Forces 13 101 13 [1,6,0,9,0,4,0,8,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323239 : Forces 13 101 13 [1,6,12,9,0,4,0,8,11,10,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step323240 : Forces 13 101 13 [1,6,0,9,12,4,0,8,11,10,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step323241 : Forces 13 101 13 [1,6,0,9,0,4,12,8,11,10,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step229511 : Forces 13 101 12 [1,6,0,9,0,4,0,8,11,10,3,2] [] Required := by
  refine splitGap ?_ step323238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323239⟩, True.intro⟩, step323240⟩, True.intro⟩, step323241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150323 : Forces 13 101 11 [1,6,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step229507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229508⟩, True.intro⟩, step229509⟩, True.intro⟩, step229510⟩, True.intro⟩, step229511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88049 : Forces 13 101 10 [1,6,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step150318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150319⟩, True.intro⟩, step150320⟩, True.intro⟩, step150321⟩, True.intro⟩, step150322⟩, step150323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150324 : Forces 13 101 11 [1,6,0,0,9,4,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step229512 : Forces 13 101 12 [1,6,10,0,9,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step323242 : Forces 13 101 13 [1,6,10,11,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323243 : Forces 13 101 13 [1,6,10,11,9,4,12,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step323244 : Forces 13 101 13 [1,6,10,11,9,4,0,8,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323245 : Forces 13 101 13 [1,6,10,11,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229513 : Forces 13 101 12 [1,6,10,11,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323243⟩, True.intro⟩, step323244⟩, step323245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323246 : Forces 13 101 13 [1,6,10,0,9,4,11,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step323247 : Forces 13 101 13 [1,6,10,12,9,4,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a50),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step426188 : Forces 13 101 15 [1,6,10,0,9,4,11,8,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426189 : Forces 13 101 15 [1,6,10,14,9,4,11,8,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step426190 : Forces 13 101 15 [1,6,10,0,9,4,11,8,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390548 : Forces 13 101 14 [1,6,10,0,9,4,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step426188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323248 : Forces 13 101 13 [1,6,10,0,9,4,11,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390548
  decide +kernel

theorem step323249 : Forces 13 101 13 [1,6,10,0,9,4,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229514 : Forces 13 101 12 [1,6,10,0,9,4,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323248⟩, step323249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323250 : Forces 13 101 13 [1,6,10,0,9,4,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426191 : Forces 13 101 15 [1,6,10,12,9,4,0,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426192 : Forces 13 101 15 [1,6,10,12,9,4,14,8,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step426193 : Forces 13 101 15 [1,6,10,12,9,4,0,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390549 : Forces 13 101 14 [1,6,10,12,9,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step426191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426192⟩, True.intro⟩, True.intro⟩, step426193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323251 : Forces 13 101 13 [1,6,10,12,9,4,0,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390549
  decide +kernel

theorem step323252 : Forces 13 101 13 [1,6,10,0,9,4,12,8,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323253 : Forces 13 101 13 [1,6,10,0,9,4,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229515 : Forces 13 101 12 [1,6,10,0,9,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323251⟩, True.intro⟩, True.intro⟩, step323252⟩, True.intro⟩, True.intro⟩, step323253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229516 : Forces 13 101 12 [1,6,10,0,9,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150325 : Forces 13 101 11 [1,6,10,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229513⟩, True.intro⟩, True.intro⟩, step229514⟩, True.intro⟩, step229515⟩, step229516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229517 : Forces 13 101 12 [1,6,0,10,9,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323254 : Forces 13 101 13 [1,6,11,10,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step323255 : Forces 13 101 13 [1,6,11,10,9,4,12,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step323256 : Forces 13 101 13 [1,6,11,10,9,4,0,8,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step323257 : Forces 13 101 13 [1,6,11,10,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229518 : Forces 13 101 12 [1,6,11,10,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323255⟩, True.intro⟩, step323256⟩, step323257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229519 : Forces 13 101 12 [1,6,0,10,9,4,11,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step229520 : Forces 13 101 12 [1,6,0,10,9,4,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step323258 : Forces 13 101 13 [1,6,0,10,9,4,0,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323259 : Forces 13 101 13 [1,6,12,10,9,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step323260 : Forces 13 101 13 [1,6,0,10,9,4,12,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step323261 : Forces 13 101 13 [1,6,0,10,9,4,0,8,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step229521 : Forces 13 101 12 [1,6,0,10,9,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step323258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323260⟩, True.intro⟩, step323261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150326 : Forces 13 101 11 [1,6,0,10,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229519⟩, True.intro⟩, step229520⟩, step229521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229522 : Forces 13 101 12 [1,6,0,0,9,4,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step229523 : Forces 13 101 12 [1,6,11,0,9,4,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step323262 : Forces 13 101 13 [1,6,0,11,9,4,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323263 : Forces 13 101 13 [1,6,12,11,9,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step323264 : Forces 13 101 13 [1,6,0,11,9,4,10,8,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323265 : Forces 13 101 13 [1,6,0,11,9,4,10,8,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step229524 : Forces 13 101 12 [1,6,0,11,9,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323264⟩, step323265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323266 : Forces 13 101 13 [1,6,0,0,9,4,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323267 : Forces 13 101 13 [1,6,12,0,9,4,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step442230 : Forces 13 101 16 [1,6,0,12,9,4,10,8,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442231 : Forces 13 101 16 [1,6,15,12,9,4,10,8,11,0,3,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step442232 : Forces 13 101 16 [1,6,0,12,9,4,10,8,11,15,3,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step426194 : Forces 13 101 15 [1,6,0,12,9,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step442230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390550 : Forces 13 101 14 [1,6,0,12,9,4,10,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426194
  decide +kernel

theorem step323268 : Forces 13 101 13 [1,6,0,12,9,4,10,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390550
  decide +kernel

theorem step323269 : Forces 13 101 13 [1,6,0,0,9,4,10,8,11,12,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step229525 : Forces 13 101 12 [1,6,0,0,9,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323267⟩, step323268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229526 : Forces 13 101 12 [1,6,0,0,9,4,10,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150327 : Forces 13 101 11 [1,6,0,0,9,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229523⟩, step229524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229525⟩, step229526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229527 : Forces 13 101 12 [1,6,0,0,9,4,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step229528 : Forces 13 101 12 [1,6,11,0,9,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step323270 : Forces 13 101 13 [1,6,0,11,9,4,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323271 : Forces 13 101 13 [1,6,12,11,9,4,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323272 : Forces 13 101 13 [1,6,0,11,9,4,12,8,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step426195 : Forces 13 101 15 [1,6,0,11,9,4,0,8,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426196 : Forces 13 101 15 [1,6,14,11,9,4,0,8,10,12,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step426197 : Forces 13 101 15 [1,6,0,11,9,4,14,8,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step390551 : Forces 13 101 14 [1,6,0,11,9,4,0,8,10,12,3,2] [] Required := by
  refine splitGap ?_ step426195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323273 : Forces 13 101 13 [1,6,0,11,9,4,0,8,10,12,3,2] [] Required := by
  refine advance 4 6 ?_ step390551
  decide +kernel

theorem step229529 : Forces 13 101 12 [1,6,0,11,9,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323272⟩, True.intro⟩, True.intro⟩, step323273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323274 : Forces 13 101 13 [1,6,0,0,9,4,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323275 : Forces 13 101 13 [1,6,12,0,9,4,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step426198 : Forces 13 101 15 [1,6,0,12,9,4,11,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426199 : Forces 13 101 15 [1,6,14,12,9,4,11,8,10,0,3,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step426200 : Forces 13 101 15 [1,6,0,12,9,4,11,8,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390552 : Forces 13 101 14 [1,6,0,12,9,4,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step426198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323276 : Forces 13 101 13 [1,6,0,12,9,4,11,8,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390552
  decide +kernel

theorem step323277 : Forces 13 101 13 [1,6,0,0,9,4,11,8,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229530 : Forces 13 101 12 [1,6,0,0,9,4,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323275⟩, step323276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323278 : Forces 13 101 13 [1,6,0,0,9,4,0,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step323279 : Forces 13 101 13 [1,6,12,0,9,4,0,8,10,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323280 : Forces 13 101 13 [1,6,0,12,9,4,0,8,10,11,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step323281 : Forces 13 101 13 [1,6,0,0,9,4,12,8,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229531 : Forces 13 101 12 [1,6,0,0,9,4,0,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step323278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323279⟩, step323280⟩, True.intro⟩, True.intro⟩, step323281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150328 : Forces 13 101 11 [1,6,0,0,9,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step229527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229528⟩, step229529⟩, True.intro⟩, True.intro⟩, step229530⟩, True.intro⟩, True.intro⟩, step229531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150329 : Forces 13 101 11 [1,6,0,0,9,4,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88050 : Forces 13 101 10 [1,6,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step150324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150325⟩, step150326⟩, True.intro⟩, True.intro⟩, step150327⟩, True.intro⟩, step150328⟩, step150329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150330 : Forces 13 101 11 [1,6,0,0,0,4,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step150331 : Forces 13 101 11 [1,6,10,0,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step229532 : Forces 13 101 12 [1,6,0,10,0,4,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229533 : Forces 13 101 12 [1,6,11,10,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step229534 : Forces 13 101 12 [1,6,0,10,11,4,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step323282 : Forces 13 101 13 [1,6,0,10,0,4,9,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323283 : Forces 13 101 13 [1,6,12,10,0,4,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step426201 : Forces 13 101 15 [1,6,0,10,12,4,9,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426202 : Forces 13 101 15 [1,6,14,10,12,4,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step426203 : Forces 13 101 15 [1,6,0,10,12,4,9,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390553 : Forces 13 101 14 [1,6,0,10,12,4,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step426201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323284 : Forces 13 101 13 [1,6,0,10,12,4,9,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390553
  decide +kernel

theorem step323285 : Forces 13 101 13 [1,6,0,10,0,4,9,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229535 : Forces 13 101 12 [1,6,0,10,0,4,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323283⟩, True.intro⟩, step323284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323286 : Forces 13 101 13 [1,6,0,10,0,4,9,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step323287 : Forces 13 101 13 [1,6,12,10,0,4,9,8,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step323288 : Forces 13 101 13 [1,6,0,10,12,4,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step442233 : Forces 13 101 16 [1,6,0,10,0,4,9,8,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442234 : Forces 13 101 16 [1,6,15,10,0,4,9,8,12,11,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step442235 : Forces 13 101 16 [1,6,0,10,15,4,9,8,12,11,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step426204 : Forces 13 101 15 [1,6,0,10,0,4,9,8,12,11,3,2] [] Required := by
  refine splitGap ?_ step442233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442234⟩, True.intro⟩, step442235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390554 : Forces 13 101 14 [1,6,0,10,0,4,9,8,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426204
  decide +kernel

theorem step323289 : Forces 13 101 13 [1,6,0,10,0,4,9,8,12,11,3,2] [] Required := by
  refine advance 5 7 ?_ step390554
  decide +kernel

theorem step229536 : Forces 13 101 12 [1,6,0,10,0,4,9,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step323286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323287⟩, True.intro⟩, step323288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150332 : Forces 13 101 11 [1,6,0,10,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229533⟩, True.intro⟩, step229534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229535⟩, step229536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229537 : Forces 13 101 12 [1,6,0,0,10,4,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step229538 : Forces 13 101 12 [1,6,11,0,10,4,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step229539 : Forces 13 101 12 [1,6,0,11,10,4,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step323290 : Forces 13 101 13 [1,6,0,0,10,4,9,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323291 : Forces 13 101 13 [1,6,12,0,10,4,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step442236 : Forces 13 101 16 [1,6,0,12,10,4,9,8,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442237 : Forces 13 101 16 [1,6,15,12,10,4,9,8,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442238 : Forces 13 101 16 [1,6,0,12,10,4,9,8,11,15,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step426205 : Forces 13 101 15 [1,6,0,12,10,4,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step442236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390555 : Forces 13 101 14 [1,6,0,12,10,4,9,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426205
  decide +kernel

theorem step323292 : Forces 13 101 13 [1,6,0,12,10,4,9,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390555
  decide +kernel

theorem step323293 : Forces 13 101 13 [1,6,0,0,10,4,9,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229540 : Forces 13 101 12 [1,6,0,0,10,4,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323291⟩, step323292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229541 : Forces 13 101 12 [1,6,0,0,10,4,9,8,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150333 : Forces 13 101 11 [1,6,0,0,10,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229538⟩, step229539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229540⟩, step229541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229542 : Forces 13 101 12 [1,6,0,0,0,4,9,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step229543 : Forces 13 101 12 [1,6,11,0,0,4,9,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step323294 : Forces 13 101 13 [1,6,0,11,0,4,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323295 : Forces 13 101 13 [1,6,12,11,0,4,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323296 : Forces 13 101 13 [1,6,0,11,12,4,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323297 : Forces 13 101 13 [1,6,0,11,0,4,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229544 : Forces 13 101 12 [1,6,0,11,0,4,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323295⟩, True.intro⟩, step323296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323298 : Forces 13 101 13 [1,6,0,0,11,4,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323299 : Forces 13 101 13 [1,6,12,0,11,4,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323300 : Forces 13 101 13 [1,6,0,12,11,4,9,8,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323301 : Forces 13 101 13 [1,6,0,0,11,4,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229545 : Forces 13 101 12 [1,6,0,0,11,4,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step323298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323299⟩, step323300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229546 : Forces 13 101 12 [1,6,0,0,0,4,9,8,10,11,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step150334 : Forces 13 101 11 [1,6,0,0,0,4,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step229542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229543⟩, step229544⟩, step229545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150335 : Forces 13 101 11 [1,6,0,0,0,4,9,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88051 : Forces 13 101 10 [1,6,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step150330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150331⟩, step150332⟩, step150333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150334⟩, step150335⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
