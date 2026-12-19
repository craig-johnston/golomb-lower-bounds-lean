import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96184 : Forces 13 101 10 [3,1,0,0,0,0,0,5,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step96185 : Forces 13 101 10 [3,1,9,0,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482699e68a41852082902),(1177,p 0x192949226962108),(3529,p 0x1e6962108)] ?_
  decide +kernel

theorem step160975 : Forces 13 101 11 [3,1,0,9,0,0,0,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step160976 : Forces 13 101 11 [3,1,10,9,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41344d18a40a51852882942),(1818,p 0xa52889a294a),(1818,p 0x79a294a),(1819,p 0x318c)] ?_
  decide +kernel

theorem step245718 : Forces 13 101 12 [3,1,0,9,10,0,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step245719 : Forces 13 101 12 [3,1,11,9,10,0,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400229 : Forces 13 101 14 [3,1,0,9,10,11,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400230 : Forces 13 101 14 [3,1,13,9,10,11,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step430669 : Forces 13 101 15 [3,1,0,9,10,11,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430670 : Forces 13 101 15 [3,1,14,9,10,11,13,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step430671 : Forces 13 101 15 [3,1,0,9,10,11,13,5,7,14,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400231 : Forces 13 101 14 [3,1,0,9,10,11,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400232 : Forces 13 101 14 [3,1,0,9,10,11,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341760 : Forces 13 101 13 [3,1,0,9,10,11,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400231⟩, True.intro⟩, True.intro⟩, step400232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245720 : Forces 13 101 12 [3,1,0,9,10,11,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341760
  decide +kernel

theorem step400233 : Forces 13 101 14 [3,1,0,9,10,0,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400234 : Forces 13 101 14 [3,1,13,9,10,0,11,5,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400235 : Forces 13 101 14 [3,1,0,9,10,13,11,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400236 : Forces 13 101 14 [3,1,0,9,10,0,11,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341761 : Forces 13 101 13 [3,1,0,9,10,0,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400234⟩, True.intro⟩, True.intro⟩, step400235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245721 : Forces 13 101 12 [3,1,0,9,10,0,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341761
  decide +kernel

theorem step245722 : Forces 13 101 12 [3,1,0,9,10,0,0,5,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160977 : Forces 13 101 11 [3,1,0,9,10,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245719⟩, True.intro⟩, True.intro⟩, step245720⟩, step245721⟩, True.intro⟩, True.intro⟩, step245722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245723 : Forces 13 101 12 [3,1,0,9,0,10,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245724 : Forces 13 101 12 [3,1,11,9,0,10,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400237 : Forces 13 101 14 [3,1,0,9,11,10,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400238 : Forces 13 101 14 [3,1,13,9,11,10,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step430672 : Forces 13 101 15 [3,1,0,9,11,10,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430673 : Forces 13 101 15 [3,1,14,9,11,10,13,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step430674 : Forces 13 101 15 [3,1,0,9,11,10,13,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step400239 : Forces 13 101 14 [3,1,0,9,11,10,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400240 : Forces 13 101 14 [3,1,0,9,11,10,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341762 : Forces 13 101 13 [3,1,0,9,11,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400239⟩, True.intro⟩, True.intro⟩, step400240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245725 : Forces 13 101 12 [3,1,0,9,11,10,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341762
  decide +kernel

theorem step400241 : Forces 13 101 14 [3,1,0,9,0,10,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400242 : Forces 13 101 14 [3,1,13,9,0,10,11,5,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400243 : Forces 13 101 14 [3,1,0,9,13,10,11,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400244 : Forces 13 101 14 [3,1,0,9,0,10,11,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341763 : Forces 13 101 13 [3,1,0,9,0,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400242⟩, True.intro⟩, step400243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245726 : Forces 13 101 12 [3,1,0,9,0,10,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341763
  decide +kernel

theorem step245727 : Forces 13 101 12 [3,1,0,9,0,10,0,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160978 : Forces 13 101 11 [3,1,0,9,0,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245724⟩, True.intro⟩, step245725⟩, True.intro⟩, step245726⟩, True.intro⟩, True.intro⟩, step245727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245728 : Forces 13 101 12 [3,1,0,9,0,0,10,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245729 : Forces 13 101 12 [3,1,11,9,0,0,10,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step245730 : Forces 13 101 12 [3,1,0,9,11,0,10,5,7,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step400245 : Forces 13 101 14 [3,1,0,9,0,11,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400246 : Forces 13 101 14 [3,1,13,9,0,11,10,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step400247 : Forces 13 101 14 [3,1,0,9,13,11,10,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step400248 : Forces 13 101 14 [3,1,0,9,0,11,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341764 : Forces 13 101 13 [3,1,0,9,0,11,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400246⟩, True.intro⟩, step400247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245731 : Forces 13 101 12 [3,1,0,9,0,11,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341764
  decide +kernel

theorem step245732 : Forces 13 101 12 [3,1,0,9,0,0,10,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160979 : Forces 13 101 11 [3,1,0,9,0,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245729⟩, True.intro⟩, step245730⟩, step245731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160980 : Forces 13 101 11 [3,1,0,9,0,0,0,5,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96186 : Forces 13 101 10 [3,1,0,9,0,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step160975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160976⟩, True.intro⟩, step160977⟩, step160978⟩, step160979⟩, True.intro⟩, True.intro⟩, step160980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160981 : Forces 13 101 11 [3,1,0,0,9,0,0,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step160982 : Forces 13 101 11 [3,1,10,0,9,0,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step245733 : Forces 13 101 12 [3,1,0,10,9,0,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step245734 : Forces 13 101 12 [3,1,11,10,9,0,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400249 : Forces 13 101 14 [3,1,0,10,9,11,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400250 : Forces 13 101 14 [3,1,13,10,9,11,0,5,7,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step430675 : Forces 13 101 15 [3,1,0,10,9,11,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430676 : Forces 13 101 15 [3,1,14,10,9,11,13,5,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step430677 : Forces 13 101 15 [3,1,0,10,9,11,13,5,7,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step400251 : Forces 13 101 14 [3,1,0,10,9,11,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400252 : Forces 13 101 14 [3,1,0,10,9,11,0,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341765 : Forces 13 101 13 [3,1,0,10,9,11,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400251⟩, True.intro⟩, True.intro⟩, step400252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245735 : Forces 13 101 12 [3,1,0,10,9,11,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341765
  decide +kernel

theorem step400253 : Forces 13 101 14 [3,1,0,10,9,0,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400254 : Forces 13 101 14 [3,1,13,10,9,0,11,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step430678 : Forces 13 101 15 [3,1,0,10,9,13,11,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430679 : Forces 13 101 15 [3,1,14,10,9,13,11,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step430680 : Forces 13 101 15 [3,1,0,10,9,13,11,5,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step400255 : Forces 13 101 14 [3,1,0,10,9,13,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400256 : Forces 13 101 14 [3,1,0,10,9,0,11,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341766 : Forces 13 101 13 [3,1,0,10,9,0,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400254⟩, True.intro⟩, True.intro⟩, step400255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245736 : Forces 13 101 12 [3,1,0,10,9,0,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341766
  decide +kernel

theorem step245737 : Forces 13 101 12 [3,1,0,10,9,0,0,5,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160983 : Forces 13 101 11 [3,1,0,10,9,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245734⟩, True.intro⟩, True.intro⟩, step245735⟩, step245736⟩, True.intro⟩, True.intro⟩, step245737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245738 : Forces 13 101 12 [3,1,0,0,9,10,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245739 : Forces 13 101 12 [3,1,11,0,9,10,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400257 : Forces 13 101 14 [3,1,0,11,9,10,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400258 : Forces 13 101 14 [3,1,13,11,9,10,0,5,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step430681 : Forces 13 101 15 [3,1,0,11,9,10,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430682 : Forces 13 101 15 [3,1,14,11,9,10,13,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step430683 : Forces 13 101 15 [3,1,0,11,9,10,13,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step400259 : Forces 13 101 14 [3,1,0,11,9,10,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400260 : Forces 13 101 14 [3,1,0,11,9,10,0,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341767 : Forces 13 101 13 [3,1,0,11,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400259⟩, True.intro⟩, True.intro⟩, step400260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245740 : Forces 13 101 12 [3,1,0,11,9,10,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341767
  decide +kernel

theorem step400261 : Forces 13 101 14 [3,1,0,0,9,10,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443798 : Forces 13 101 16 [3,1,13,0,9,10,11,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450870 : Forces 13 101 19 [3,1,13,15,9,10,11,5,7,0,6,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450871 : Forces 13 101 19 [3,1,13,15,9,10,11,5,7,18,6,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step450464 : Forces 13 101 18 [3,1,13,15,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step450870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449052 : Forces 13 101 17 [3,1,13,15,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step450464
  decide +kernel

theorem step443799 : Forces 13 101 16 [3,1,13,15,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step449052
  decide +kernel

theorem step443800 : Forces 13 101 16 [3,1,13,0,9,10,11,5,7,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step430684 : Forces 13 101 15 [3,1,13,0,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step443798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400262 : Forces 13 101 14 [3,1,13,0,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430684
  decide +kernel

theorem step430685 : Forces 13 101 15 [3,1,0,13,9,10,11,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450465 : Forces 13 101 18 [3,1,14,13,9,10,11,5,7,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450466 : Forces 13 101 18 [3,1,14,13,9,10,11,5,7,17,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step449053 : Forces 13 101 17 [3,1,14,13,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step450465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443801 : Forces 13 101 16 [3,1,14,13,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step449053
  decide +kernel

theorem step430686 : Forces 13 101 15 [3,1,14,13,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step443801
  decide +kernel

theorem step430687 : Forces 13 101 15 [3,1,0,13,9,10,11,5,7,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step400263 : Forces 13 101 14 [3,1,0,13,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400264 : Forces 13 101 14 [3,1,0,0,9,10,11,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341768 : Forces 13 101 13 [3,1,0,0,9,10,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400262⟩, step400263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245741 : Forces 13 101 12 [3,1,0,0,9,10,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341768
  decide +kernel

theorem step245742 : Forces 13 101 12 [3,1,0,0,9,10,0,5,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160984 : Forces 13 101 11 [3,1,0,0,9,10,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245739⟩, step245740⟩, True.intro⟩, True.intro⟩, step245741⟩, True.intro⟩, True.intro⟩, step245742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245743 : Forces 13 101 12 [3,1,0,0,9,0,10,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245744 : Forces 13 101 12 [3,1,11,0,9,0,10,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step245745 : Forces 13 101 12 [3,1,0,11,9,0,10,5,7,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step400265 : Forces 13 101 14 [3,1,0,0,9,11,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400266 : Forces 13 101 14 [3,1,13,0,9,11,10,5,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step400267 : Forces 13 101 14 [3,1,0,13,9,11,10,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step400268 : Forces 13 101 14 [3,1,0,0,9,11,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341769 : Forces 13 101 13 [3,1,0,0,9,11,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400266⟩, step400267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245746 : Forces 13 101 12 [3,1,0,0,9,11,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341769
  decide +kernel

theorem step245747 : Forces 13 101 12 [3,1,0,0,9,0,10,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160985 : Forces 13 101 11 [3,1,0,0,9,0,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245744⟩, step245745⟩, True.intro⟩, step245746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160986 : Forces 13 101 11 [3,1,0,0,9,0,0,5,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96187 : Forces 13 101 10 [3,1,0,0,9,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step160981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160982⟩, step160983⟩, True.intro⟩, step160984⟩, step160985⟩, True.intro⟩, True.intro⟩, step160986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160987 : Forces 13 101 11 [3,1,0,0,0,9,0,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160988 : Forces 13 101 11 [3,1,10,0,0,9,0,5,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41324e61e68a41852082902),(1,p 0x529420e7162108),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step245748 : Forces 13 101 12 [3,1,0,10,0,9,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245749 : Forces 13 101 12 [3,1,11,10,0,9,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400269 : Forces 13 101 14 [3,1,0,10,11,9,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step443802 : Forces 13 101 16 [3,1,13,10,11,9,0,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443803 : Forces 13 101 16 [3,1,13,10,11,9,15,5,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step443804 : Forces 13 101 16 [3,1,13,10,11,9,0,5,7,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430688 : Forces 13 101 15 [3,1,13,10,11,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step443802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443803⟩, True.intro⟩, True.intro⟩, step443804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400270 : Forces 13 101 14 [3,1,13,10,11,9,0,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430688
  decide +kernel

theorem step430689 : Forces 13 101 15 [3,1,0,10,11,9,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430690 : Forces 13 101 15 [3,1,14,10,11,9,13,5,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step430691 : Forces 13 101 15 [3,1,0,10,11,9,13,5,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step400271 : Forces 13 101 14 [3,1,0,10,11,9,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400272 : Forces 13 101 14 [3,1,0,10,11,9,0,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step341770 : Forces 13 101 13 [3,1,0,10,11,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400271⟩, True.intro⟩, True.intro⟩, step400272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245750 : Forces 13 101 12 [3,1,0,10,11,9,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341770
  decide +kernel

theorem step400273 : Forces 13 101 14 [3,1,0,10,0,9,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400274 : Forces 13 101 14 [3,1,13,10,0,9,11,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step400275 : Forces 13 101 14 [3,1,0,10,13,9,11,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step400276 : Forces 13 101 14 [3,1,0,10,0,9,11,5,7,13,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step341771 : Forces 13 101 13 [3,1,0,10,0,9,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400274⟩, True.intro⟩, step400275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245751 : Forces 13 101 12 [3,1,0,10,0,9,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341771
  decide +kernel

theorem step245752 : Forces 13 101 12 [3,1,0,10,0,9,0,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160989 : Forces 13 101 11 [3,1,0,10,0,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245749⟩, True.intro⟩, step245750⟩, True.intro⟩, step245751⟩, True.intro⟩, True.intro⟩, step245752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245753 : Forces 13 101 12 [3,1,0,0,10,9,0,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245754 : Forces 13 101 12 [3,1,11,0,10,9,0,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400277 : Forces 13 101 14 [3,1,0,11,10,9,0,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step443805 : Forces 13 101 16 [3,1,13,11,10,9,0,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443806 : Forces 13 101 16 [3,1,13,11,10,9,15,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step443807 : Forces 13 101 16 [3,1,13,11,10,9,0,5,7,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step430692 : Forces 13 101 15 [3,1,13,11,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step443805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443806⟩, True.intro⟩, True.intro⟩, step443807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400278 : Forces 13 101 14 [3,1,13,11,10,9,0,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430692
  decide +kernel

theorem step430693 : Forces 13 101 15 [3,1,0,11,10,9,13,5,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430694 : Forces 13 101 15 [3,1,14,11,10,9,13,5,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step430695 : Forces 13 101 15 [3,1,0,11,10,9,13,5,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step400279 : Forces 13 101 14 [3,1,0,11,10,9,13,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step430693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400280 : Forces 13 101 14 [3,1,0,11,10,9,0,5,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step341772 : Forces 13 101 13 [3,1,0,11,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400279⟩, True.intro⟩, True.intro⟩, step400280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245755 : Forces 13 101 12 [3,1,0,11,10,9,0,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341772
  decide +kernel

theorem step400281 : Forces 13 101 14 [3,1,0,0,10,9,11,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443808 : Forces 13 101 16 [3,1,13,0,10,9,11,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443809 : Forces 13 101 16 [3,1,13,15,10,9,11,5,7,0,6,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step443810 : Forces 13 101 16 [3,1,13,0,10,9,11,5,7,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step430696 : Forces 13 101 15 [3,1,13,0,10,9,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step443808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400282 : Forces 13 101 14 [3,1,13,0,10,9,11,5,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430696
  decide +kernel

theorem step400283 : Forces 13 101 14 [3,1,0,13,10,9,11,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step400284 : Forces 13 101 14 [3,1,0,0,10,9,11,5,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341773 : Forces 13 101 13 [3,1,0,0,10,9,11,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400282⟩, step400283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245756 : Forces 13 101 12 [3,1,0,0,10,9,11,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341773
  decide +kernel

theorem step245757 : Forces 13 101 12 [3,1,0,0,10,9,0,5,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160990 : Forces 13 101 11 [3,1,0,0,10,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245754⟩, step245755⟩, True.intro⟩, True.intro⟩, step245756⟩, True.intro⟩, True.intro⟩, step245757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245758 : Forces 13 101 12 [3,1,0,0,0,9,10,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245759 : Forces 13 101 12 [3,1,11,0,0,9,10,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400285 : Forces 13 101 14 [3,1,0,11,0,9,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400286 : Forces 13 101 14 [3,1,13,11,0,9,10,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step400287 : Forces 13 101 14 [3,1,0,11,13,9,10,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step400288 : Forces 13 101 14 [3,1,0,11,0,9,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step341774 : Forces 13 101 13 [3,1,0,11,0,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400286⟩, True.intro⟩, step400287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245760 : Forces 13 101 12 [3,1,0,11,0,9,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341774
  decide +kernel

theorem step400289 : Forces 13 101 14 [3,1,0,0,11,9,10,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400290 : Forces 13 101 14 [3,1,13,0,11,9,10,5,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step400291 : Forces 13 101 14 [3,1,0,13,11,9,10,5,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step400292 : Forces 13 101 14 [3,1,0,0,11,9,10,5,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step341775 : Forces 13 101 13 [3,1,0,0,11,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400290⟩, step400291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245761 : Forces 13 101 12 [3,1,0,0,11,9,10,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341775
  decide +kernel

theorem step245762 : Forces 13 101 12 [3,1,0,0,0,9,10,5,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step160991 : Forces 13 101 11 [3,1,0,0,0,9,10,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245759⟩, step245760⟩, step245761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160992 : Forces 13 101 11 [3,1,0,0,0,9,0,5,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96188 : Forces 13 101 10 [3,1,0,0,0,9,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step160987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160988⟩, step160989⟩, step160990⟩, True.intro⟩, step160991⟩, True.intro⟩, True.intro⟩, step160992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160993 : Forces 13 101 11 [3,1,0,0,0,0,9,5,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step160994 : Forces 13 101 11 [3,1,10,0,0,0,9,5,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step245763 : Forces 13 101 12 [3,1,0,10,0,0,9,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245764 : Forces 13 101 12 [3,1,11,10,0,0,9,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step245765 : Forces 13 101 12 [3,1,0,10,11,0,9,5,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step400293 : Forces 13 101 14 [3,1,0,10,0,11,9,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400294 : Forces 13 101 14 [3,1,13,10,0,11,9,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step443811 : Forces 13 101 16 [3,1,0,10,13,11,9,5,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443812 : Forces 13 101 16 [3,1,15,10,13,11,9,5,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step443813 : Forces 13 101 16 [3,1,0,10,13,11,9,5,7,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step430697 : Forces 13 101 15 [3,1,0,10,13,11,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step443811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400295 : Forces 13 101 14 [3,1,0,10,13,11,9,5,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step430697
  decide +kernel

theorem step400296 : Forces 13 101 14 [3,1,0,10,0,11,9,5,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step341776 : Forces 13 101 13 [3,1,0,10,0,11,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400294⟩, True.intro⟩, step400295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245766 : Forces 13 101 12 [3,1,0,10,0,11,9,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341776
  decide +kernel

theorem step245767 : Forces 13 101 12 [3,1,0,10,0,0,9,5,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160995 : Forces 13 101 11 [3,1,0,10,0,0,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245764⟩, True.intro⟩, step245765⟩, step245766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160996 : Forces 13 101 11 [3,1,0,0,10,0,9,5,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step245768 : Forces 13 101 12 [3,1,0,0,0,10,9,5,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245769 : Forces 13 101 12 [3,1,11,0,0,10,9,5,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400297 : Forces 13 101 14 [3,1,0,11,0,10,9,5,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400298 : Forces 13 101 14 [3,1,13,11,0,10,9,5,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step400299 : Forces 13 101 14 [3,1,0,11,13,10,9,5,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step400300 : Forces 13 101 14 [3,1,0,11,0,10,9,5,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step341777 : Forces 13 101 13 [3,1,0,11,0,10,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step400297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400298⟩, True.intro⟩, step400299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245770 : Forces 13 101 12 [3,1,0,11,0,10,9,5,7,0,6,2] [] Required := by
  refine advance 7 9 ?_ step341777
  decide +kernel

theorem step245771 : Forces 13 101 12 [3,1,0,0,11,10,9,5,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step245772 : Forces 13 101 12 [3,1,0,0,0,10,9,5,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step160997 : Forces 13 101 11 [3,1,0,0,0,10,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step245768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245769⟩, step245770⟩, step245771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160998 : Forces 13 101 11 [3,1,0,0,0,0,9,5,7,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step96189 : Forces 13 101 10 [3,1,0,0,0,0,9,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step160993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160994⟩, step160995⟩, step160996⟩, step160997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96190 : Forces 13 101 10 [3,1,0,0,0,0,0,5,7,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step46867 : Forces 13 101 9 [3,1,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine splitGap ?_ step96184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96185⟩, step96186⟩, step96187⟩, step96188⟩, step96189⟩, True.intro⟩, True.intro⟩, step96190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20457 : Forces 13 101 8 [3,1,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46867
  decide +kernel

end Pure13L101
