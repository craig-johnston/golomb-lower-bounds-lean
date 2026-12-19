import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40371 : Forces 14 118 11 [1,6,0,0,0,8,0,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step40372 : Forces 14 118 11 [1,6,10,0,0,8,0,0,4,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9255324e61e68a41842082102),(1177,p 0xa94a4933c73986962106),(588,p 0xa94a4933c73986922106),(588,p 0x52944cf1ce61a2108),(588,p 0x52944cf1ce6162108)] ?_
  decide +kernel

theorem step77507 : Forces 14 118 12 [1,6,0,10,0,8,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77508 : Forces 14 118 12 [1,6,11,10,0,8,0,0,4,0,9,3,2] [] Required := by
  refine priced 10000 [(769,p 0x6cd524aa649cc3c62902946),(769,p 0x2a52924cf1ce61a2948),(770,p 0x52944cf1ce61a2948),(769,p 0x14a5133c7398294a)] ?_
  decide +kernel

theorem step157059 : Forces 14 118 14 [1,6,0,10,11,8,0,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step157060 : Forces 14 118 14 [1,6,13,10,11,8,0,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step157061 : Forces 14 118 14 [1,6,0,10,11,8,13,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180012 : Forces 14 118 16 [1,6,0,10,11,8,0,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step180013 : Forces 14 118 16 [1,6,15,10,11,8,0,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step184440 : Forces 14 118 17 [1,6,0,10,11,8,15,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184441 : Forces 14 118 17 [1,6,16,10,11,8,15,13,4,0,9,3,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step184442 : Forces 14 118 17 [1,6,0,10,11,8,15,13,4,16,9,3,2] [] Required := by
  refine collision 6 8 9 12 28 ?_
  decide +kernel

theorem step180014 : Forces 14 118 16 [1,6,0,10,11,8,15,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180015 : Forces 14 118 16 [1,6,0,10,11,8,0,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step172037 : Forces 14 118 15 [1,6,0,10,11,8,0,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180014⟩, True.intro⟩, True.intro⟩, step180015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157062 : Forces 14 118 14 [1,6,0,10,11,8,0,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172037
  decide +kernel

theorem step157063 : Forces 14 118 14 [1,6,0,10,11,8,0,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step125570 : Forces 14 118 13 [1,6,0,10,11,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157061⟩, step157062⟩, True.intro⟩, step157063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77509 : Forces 14 118 12 [1,6,0,10,11,8,0,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125570
  decide +kernel

theorem step77510 : Forces 14 118 12 [1,6,0,10,0,8,11,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e31482c418820c2),(2,p 0x10840529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step77511 : Forces 14 118 12 [1,6,0,10,0,8,0,11,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a41324e61e31482c418820c2),(2,p 0xe738529418c6)] ?_
  decide +kernel

theorem step77512 : Forces 14 118 12 [1,6,0,10,0,8,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step40373 : Forces 14 118 11 [1,6,0,10,0,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77508⟩, True.intro⟩, step77509⟩, True.intro⟩, step77510⟩, step77511⟩, True.intro⟩, step77512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77513 : Forces 14 118 12 [1,6,0,0,10,8,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step77514 : Forces 14 118 12 [1,6,11,0,10,8,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step157064 : Forces 14 118 14 [1,6,0,11,10,8,0,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step157065 : Forces 14 118 14 [1,6,13,11,10,8,0,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a992730739439c8),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step157066 : Forces 14 118 14 [1,6,0,11,10,8,13,0,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180016 : Forces 14 118 16 [1,6,0,11,10,8,0,13,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step180017 : Forces 14 118 16 [1,6,15,11,10,8,0,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step184443 : Forces 14 118 17 [1,6,0,11,10,8,15,13,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184444 : Forces 14 118 17 [1,6,16,11,10,8,15,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step184445 : Forces 14 118 17 [1,6,0,11,10,8,15,13,4,16,9,3,2] [] Required := by
  refine collision 6 8 9 12 28 ?_
  decide +kernel

theorem step180018 : Forces 14 118 16 [1,6,0,11,10,8,15,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180019 : Forces 14 118 16 [1,6,0,11,10,8,0,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step172038 : Forces 14 118 15 [1,6,0,11,10,8,0,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180018⟩, True.intro⟩, True.intro⟩, step180019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157067 : Forces 14 118 14 [1,6,0,11,10,8,0,13,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172038
  decide +kernel

theorem step157068 : Forces 14 118 14 [1,6,0,11,10,8,0,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step125571 : Forces 14 118 13 [1,6,0,11,10,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157066⟩, step157067⟩, True.intro⟩, step157068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77515 : Forces 14 118 12 [1,6,0,11,10,8,0,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125571
  decide +kernel

theorem step157069 : Forces 14 118 14 [1,6,0,0,10,8,11,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157070 : Forces 14 118 14 [1,6,13,0,10,8,11,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step180020 : Forces 14 118 16 [1,6,0,13,10,8,11,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step184446 : Forces 14 118 17 [1,6,15,13,10,8,11,0,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184447 : Forces 14 118 17 [1,6,15,13,10,8,11,16,4,0,9,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step184448 : Forces 14 118 17 [1,6,15,13,10,8,11,0,4,16,9,3,2] [] Required := by
  refine collision 2 4 9 12 28 ?_
  decide +kernel

theorem step180021 : Forces 14 118 16 [1,6,15,13,10,8,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184447⟩, True.intro⟩, step184448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180022 : Forces 14 118 16 [1,6,0,13,10,8,11,15,4,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step180023 : Forces 14 118 16 [1,6,0,13,10,8,11,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step172039 : Forces 14 118 15 [1,6,0,13,10,8,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180022⟩, True.intro⟩, step180023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157071 : Forces 14 118 14 [1,6,0,13,10,8,11,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172039
  decide +kernel

theorem step157072 : Forces 14 118 14 [1,6,0,0,10,8,11,13,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step157073 : Forces 14 118 14 [1,6,0,0,10,8,11,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step125572 : Forces 14 118 13 [1,6,0,0,10,8,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157070⟩, step157071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157072⟩, True.intro⟩, step157073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77516 : Forces 14 118 12 [1,6,0,0,10,8,11,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125572
  decide +kernel

theorem step77517 : Forces 14 118 12 [1,6,0,0,10,8,0,11,4,0,9,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step77518 : Forces 14 118 12 [1,6,0,0,10,8,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step40374 : Forces 14 118 11 [1,6,0,0,10,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77514⟩, step77515⟩, True.intro⟩, True.intro⟩, step77516⟩, step77517⟩, True.intro⟩, step77518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77519 : Forces 14 118 12 [1,6,0,0,0,8,10,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step77520 : Forces 14 118 12 [1,6,11,0,0,8,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step77521 : Forces 14 118 12 [1,6,0,11,0,8,10,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e31482c418820c2),(2,p 0x10840529418c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step157074 : Forces 14 118 14 [1,6,0,0,11,8,10,0,4,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step157075 : Forces 14 118 14 [1,6,13,0,11,8,10,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step180024 : Forces 14 118 16 [1,6,0,13,11,8,10,0,4,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step184449 : Forces 14 118 17 [1,6,15,13,11,8,10,0,4,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184450 : Forces 14 118 17 [1,6,15,13,11,8,10,16,4,0,9,3,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step184451 : Forces 14 118 17 [1,6,15,13,11,8,10,0,4,16,9,3,2] [] Required := by
  refine collision 2 4 9 12 28 ?_
  decide +kernel

theorem step180025 : Forces 14 118 16 [1,6,15,13,11,8,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step184449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184450⟩, True.intro⟩, step184451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180026 : Forces 14 118 16 [1,6,0,13,11,8,10,15,4,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step180027 : Forces 14 118 16 [1,6,0,13,11,8,10,0,4,15,9,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step172040 : Forces 14 118 15 [1,6,0,13,11,8,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step180024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180026⟩, True.intro⟩, step180027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157076 : Forces 14 118 14 [1,6,0,13,11,8,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step172040
  decide +kernel

theorem step157077 : Forces 14 118 14 [1,6,0,0,11,8,10,13,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step157078 : Forces 14 118 14 [1,6,0,0,11,8,10,0,4,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step125573 : Forces 14 118 13 [1,6,0,0,11,8,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step157074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157075⟩, step157076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157077⟩, True.intro⟩, step157078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77522 : Forces 14 118 12 [1,6,0,0,11,8,10,0,4,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step125573
  decide +kernel

theorem step77523 : Forces 14 118 12 [1,6,0,0,0,8,10,11,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step77524 : Forces 14 118 12 [1,6,0,0,0,8,10,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step40375 : Forces 14 118 11 [1,6,0,0,0,8,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77520⟩, step77521⟩, step77522⟩, True.intro⟩, True.intro⟩, step77523⟩, True.intro⟩, step77524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40376 : Forces 14 118 11 [1,6,0,0,0,8,0,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40377 : Forces 14 118 11 [1,6,0,0,0,8,0,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21634 : Forces 14 118 10 [1,6,0,0,0,8,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40372⟩, step40373⟩, step40374⟩, True.intro⟩, step40375⟩, step40376⟩, True.intro⟩, step40377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21635 : Forces 14 118 10 [1,6,0,0,0,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step40378 : Forces 14 118 11 [1,6,9,0,0,0,8,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step40379 : Forces 14 118 11 [1,6,9,10,0,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77525 : Forces 14 118 12 [1,6,9,0,10,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77526 : Forces 14 118 12 [1,6,9,11,10,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step125574 : Forces 14 118 13 [1,6,9,0,10,11,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125575 : Forces 14 118 13 [1,6,9,12,10,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step125576 : Forces 14 118 13 [1,6,9,0,10,11,8,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125577 : Forces 14 118 13 [1,6,9,0,10,11,8,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125578 : Forces 14 118 13 [1,6,9,0,10,11,8,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77527 : Forces 14 118 12 [1,6,9,0,10,11,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125576⟩, True.intro⟩, step125577⟩, step125578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77528 : Forces 14 118 12 [1,6,9,0,10,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77529 : Forces 14 118 12 [1,6,9,0,10,0,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77530 : Forces 14 118 12 [1,6,9,0,10,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40380 : Forces 14 118 11 [1,6,9,0,10,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77526⟩, True.intro⟩, step77527⟩, True.intro⟩, step77528⟩, True.intro⟩, step77529⟩, step77530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77531 : Forces 14 118 12 [1,6,9,0,0,10,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step125579 : Forces 14 118 13 [1,6,9,11,0,10,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step125580 : Forces 14 118 13 [1,6,9,11,12,10,8,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step125581 : Forces 14 118 13 [1,6,9,11,0,10,8,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125582 : Forces 14 118 13 [1,6,9,11,0,10,8,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125583 : Forces 14 118 13 [1,6,9,11,0,10,8,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77532 : Forces 14 118 12 [1,6,9,11,0,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125580⟩, True.intro⟩, True.intro⟩, step125581⟩, True.intro⟩, step125582⟩, step125583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125584 : Forces 14 118 13 [1,6,9,0,11,10,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125585 : Forces 14 118 13 [1,6,9,12,11,10,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step125586 : Forces 14 118 13 [1,6,9,0,11,10,8,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125587 : Forces 14 118 13 [1,6,9,0,11,10,8,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125588 : Forces 14 118 13 [1,6,9,0,11,10,8,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77533 : Forces 14 118 12 [1,6,9,0,11,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125586⟩, True.intro⟩, step125587⟩, step125588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77534 : Forces 14 118 12 [1,6,9,0,0,10,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77535 : Forces 14 118 12 [1,6,9,0,0,10,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77536 : Forces 14 118 12 [1,6,9,0,0,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40381 : Forces 14 118 11 [1,6,9,0,0,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77532⟩, step77533⟩, True.intro⟩, True.intro⟩, step77534⟩, True.intro⟩, step77535⟩, step77536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40382 : Forces 14 118 11 [1,6,9,0,0,0,8,10,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e6962106)] ?_
  decide +kernel

theorem step77537 : Forces 14 118 12 [1,6,9,0,0,0,8,0,4,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step77538 : Forces 14 118 12 [1,6,9,11,0,0,8,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e5511ca40c51852882942),(833,p 0x366ad435692a520e4cf18a40a51852882942),(278,p 0x25081a294a)] ?_
  decide +kernel

theorem step77539 : Forces 14 118 12 [1,6,9,0,11,0,8,0,4,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step125589 : Forces 14 118 13 [1,6,9,0,0,11,8,0,4,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step125590 : Forces 14 118 13 [1,6,9,12,0,11,8,0,4,10,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x1b356a1ab495290712830f18a40c51852882942),(185,p 0x6cd5a86ad254a41c4a0c3c62902946),(556,p 0x9420294a)] ?_
  decide +kernel

theorem step157079 : Forces 14 118 14 [1,6,9,0,12,11,8,0,4,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step157080 : Forces 14 118 14 [1,6,9,13,12,11,8,0,4,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step157081 : Forces 14 118 14 [1,6,9,0,12,11,8,13,4,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step157082 : Forces 14 118 14 [1,6,9,0,12,11,8,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125591 : Forces 14 118 13 [1,6,9,0,12,11,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step157079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157081⟩, True.intro⟩, True.intro⟩, step157082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125592 : Forces 14 118 13 [1,6,9,0,0,11,8,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125593 : Forces 14 118 13 [1,6,9,0,0,11,8,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77540 : Forces 14 118 12 [1,6,9,0,0,11,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step125589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125590⟩, step125591⟩, True.intro⟩, True.intro⟩, step125592⟩, True.intro⟩, True.intro⟩, step125593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77541 : Forces 14 118 12 [1,6,9,0,0,0,8,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77542 : Forces 14 118 12 [1,6,9,0,0,0,8,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40383 : Forces 14 118 11 [1,6,9,0,0,0,8,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step77537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77538⟩, step77539⟩, step77540⟩, True.intro⟩, step77541⟩, True.intro⟩, True.intro⟩, step77542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40384 : Forces 14 118 11 [1,6,9,0,0,0,8,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21636 : Forces 14 118 10 [1,6,9,0,0,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40379⟩, step40380⟩, step40381⟩, True.intro⟩, step40382⟩, True.intro⟩, step40383⟩, step40384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40385 : Forces 14 118 11 [1,6,0,9,0,0,8,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40386 : Forces 14 118 11 [1,6,10,9,0,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77543 : Forces 14 118 12 [1,6,0,9,10,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77544 : Forces 14 118 12 [1,6,11,9,10,0,8,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step77545 : Forces 14 118 12 [1,6,0,9,10,11,8,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step77546 : Forces 14 118 12 [1,6,0,9,10,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step77547 : Forces 14 118 12 [1,6,0,9,10,0,8,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step125594 : Forces 14 118 13 [1,6,0,9,10,0,8,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125595 : Forces 14 118 13 [1,6,12,9,10,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step157083 : Forces 14 118 14 [1,6,0,9,10,12,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157084 : Forces 14 118 14 [1,6,13,9,10,12,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step180028 : Forces 14 118 16 [1,6,0,9,10,12,8,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180029 : Forces 14 118 16 [1,6,15,9,10,12,8,13,4,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step180030 : Forces 14 118 16 [1,6,0,9,10,12,8,13,4,15,11,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172041 : Forces 14 118 15 [1,6,0,9,10,12,8,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157085 : Forces 14 118 14 [1,6,0,9,10,12,8,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172041
  decide +kernel

theorem step157086 : Forces 14 118 14 [1,6,0,9,10,12,8,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step125596 : Forces 14 118 13 [1,6,0,9,10,12,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157085⟩, True.intro⟩, step157086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125597 : Forces 14 118 13 [1,6,0,9,10,0,8,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125598 : Forces 14 118 13 [1,6,0,9,10,0,8,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77548 : Forces 14 118 12 [1,6,0,9,10,0,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125595⟩, True.intro⟩, True.intro⟩, step125596⟩, True.intro⟩, step125597⟩, True.intro⟩, step125598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40387 : Forces 14 118 11 [1,6,0,9,10,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77544⟩, True.intro⟩, True.intro⟩, step77545⟩, True.intro⟩, step77546⟩, True.intro⟩, step77547⟩, step77548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77549 : Forces 14 118 12 [1,6,0,9,0,10,8,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77550 : Forces 14 118 12 [1,6,11,9,0,10,8,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step125599 : Forces 14 118 13 [1,6,0,9,11,10,8,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125600 : Forces 14 118 13 [1,6,12,9,11,10,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125601 : Forces 14 118 13 [1,6,0,9,11,10,8,12,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125602 : Forces 14 118 13 [1,6,0,9,11,10,8,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step157087 : Forces 14 118 14 [1,6,0,9,11,10,8,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157088 : Forces 14 118 14 [1,6,13,9,11,10,8,0,4,0,12,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step157089 : Forces 14 118 14 [1,6,0,9,11,10,8,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step157090 : Forces 14 118 14 [1,6,0,9,11,10,8,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125603 : Forces 14 118 13 [1,6,0,9,11,10,8,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157089⟩, True.intro⟩, step157090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77551 : Forces 14 118 12 [1,6,0,9,11,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125601⟩, True.intro⟩, step125602⟩, step125603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125604 : Forces 14 118 13 [1,6,0,9,0,10,8,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125605 : Forces 14 118 13 [1,6,12,9,0,10,8,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157091 : Forces 14 118 14 [1,6,0,9,12,10,8,11,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step157092 : Forces 14 118 14 [1,6,13,9,12,10,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157093 : Forces 14 118 14 [1,6,0,9,12,10,8,11,4,13,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step157094 : Forces 14 118 14 [1,6,0,9,12,10,8,11,4,0,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step125606 : Forces 14 118 13 [1,6,0,9,12,10,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157093⟩, step157094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125607 : Forces 14 118 13 [1,6,0,9,0,10,8,11,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125608 : Forces 14 118 13 [1,6,0,9,0,10,8,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77552 : Forces 14 118 12 [1,6,0,9,0,10,8,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125605⟩, True.intro⟩, step125606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125607⟩, step125608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77553 : Forces 14 118 12 [1,6,0,9,0,10,8,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125609 : Forces 14 118 13 [1,6,0,9,0,10,8,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125610 : Forces 14 118 13 [1,6,12,9,0,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157095 : Forces 14 118 14 [1,6,0,9,12,10,8,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157096 : Forces 14 118 14 [1,6,13,9,12,10,8,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step157097 : Forces 14 118 14 [1,6,0,9,12,10,8,13,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157098 : Forces 14 118 14 [1,6,0,9,12,10,8,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step125611 : Forces 14 118 13 [1,6,0,9,12,10,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157097⟩, True.intro⟩, step157098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125612 : Forces 14 118 13 [1,6,0,9,0,10,8,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125613 : Forces 14 118 13 [1,6,0,9,0,10,8,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77554 : Forces 14 118 12 [1,6,0,9,0,10,8,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125610⟩, True.intro⟩, step125611⟩, True.intro⟩, True.intro⟩, step125612⟩, True.intro⟩, step125613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40388 : Forces 14 118 11 [1,6,0,9,0,10,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77550⟩, True.intro⟩, step77551⟩, True.intro⟩, True.intro⟩, step77552⟩, True.intro⟩, step77553⟩, step77554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77555 : Forces 14 118 12 [1,6,0,9,0,0,8,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77556 : Forces 14 118 12 [1,6,11,9,0,0,8,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step125614 : Forces 14 118 13 [1,6,0,9,11,0,8,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125615 : Forces 14 118 13 [1,6,12,9,11,0,8,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step125616 : Forces 14 118 13 [1,6,0,9,11,12,8,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125617 : Forces 14 118 13 [1,6,0,9,11,0,8,10,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step157099 : Forces 14 118 14 [1,6,0,9,11,0,8,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step157100 : Forces 14 118 14 [1,6,13,9,11,0,8,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step184452 : Forces 14 118 17 [1,6,0,9,11,13,8,10,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184453 : Forces 14 118 17 [1,6,16,9,11,13,8,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step184454 : Forces 14 118 17 [1,6,0,9,11,13,8,10,4,16,12,3,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180031 : Forces 14 118 16 [1,6,0,9,11,13,8,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172042 : Forces 14 118 15 [1,6,0,9,11,13,8,10,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step180031
  decide +kernel

theorem step157101 : Forces 14 118 14 [1,6,0,9,11,13,8,10,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step172042
  decide +kernel

theorem step157102 : Forces 14 118 14 [1,6,0,9,11,0,8,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125618 : Forces 14 118 13 [1,6,0,9,11,0,8,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157100⟩, True.intro⟩, True.intro⟩, step157101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77557 : Forces 14 118 12 [1,6,0,9,11,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125615⟩, True.intro⟩, True.intro⟩, step125616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125617⟩, step125618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125619 : Forces 14 118 13 [1,6,0,9,0,11,8,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125620 : Forces 14 118 13 [1,6,12,9,0,11,8,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157103 : Forces 14 118 14 [1,6,0,9,12,11,8,10,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step157104 : Forces 14 118 14 [1,6,13,9,12,11,8,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step157105 : Forces 14 118 14 [1,6,0,9,12,11,8,10,4,13,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step157106 : Forces 14 118 14 [1,6,0,9,12,11,8,10,4,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step125621 : Forces 14 118 13 [1,6,0,9,12,11,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157105⟩, step157106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125622 : Forces 14 118 13 [1,6,0,9,0,11,8,10,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step157107 : Forces 14 118 14 [1,6,0,9,0,11,8,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step157108 : Forces 14 118 14 [1,6,13,9,0,11,8,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step157109 : Forces 14 118 14 [1,6,0,9,13,11,8,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step157110 : Forces 14 118 14 [1,6,0,9,0,11,8,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125623 : Forces 14 118 13 [1,6,0,9,0,11,8,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157108⟩, True.intro⟩, step157109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77558 : Forces 14 118 12 [1,6,0,9,0,11,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125620⟩, True.intro⟩, step125621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125622⟩, step125623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77559 : Forces 14 118 12 [1,6,0,9,0,0,8,10,4,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab48b5a0aa239482c518828c2),(1,p 0xd5ac79a294824418820c2)] ?_
  decide +kernel

theorem step77560 : Forces 14 118 12 [1,6,0,9,0,0,8,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40389 : Forces 14 118 11 [1,6,0,9,0,0,8,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77556⟩, True.intro⟩, step77557⟩, step77558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77559⟩, step77560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40390 : Forces 14 118 11 [1,6,0,9,0,0,8,0,4,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step77561 : Forces 14 118 12 [1,6,0,9,0,0,8,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step77562 : Forces 14 118 12 [1,6,11,9,0,0,8,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step125624 : Forces 14 118 13 [1,6,0,9,11,0,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125625 : Forces 14 118 13 [1,6,12,9,11,0,8,0,4,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step125626 : Forces 14 118 13 [1,6,0,9,11,12,8,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125627 : Forces 14 118 13 [1,6,0,9,11,0,8,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125628 : Forces 14 118 13 [1,6,0,9,11,0,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77563 : Forces 14 118 12 [1,6,0,9,11,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125625⟩, True.intro⟩, True.intro⟩, step125626⟩, True.intro⟩, step125627⟩, True.intro⟩, step125628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125629 : Forces 14 118 13 [1,6,0,9,0,11,8,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125630 : Forces 14 118 13 [1,6,12,9,0,11,8,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step172043 : Forces 14 118 15 [1,6,0,9,12,11,8,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172044 : Forces 14 118 15 [1,6,14,9,12,11,8,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step184455 : Forces 14 118 17 [1,6,0,9,12,11,8,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184456 : Forces 14 118 17 [1,6,16,9,12,11,8,14,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step184457 : Forces 14 118 17 [1,6,0,9,12,11,8,14,4,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step180032 : Forces 14 118 16 [1,6,0,9,12,11,8,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172045 : Forces 14 118 15 [1,6,0,9,12,11,8,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180032
  decide +kernel

theorem step172046 : Forces 14 118 15 [1,6,0,9,12,11,8,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step157111 : Forces 14 118 14 [1,6,0,9,12,11,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172045⟩, True.intro⟩, step172046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125631 : Forces 14 118 13 [1,6,0,9,12,11,8,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157111
  decide +kernel

theorem step172047 : Forces 14 118 15 [1,6,0,9,0,11,8,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172048 : Forces 14 118 15 [1,6,14,9,0,11,8,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step186249 : Forces 14 118 18 [1,6,0,9,14,11,8,12,4,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186250 : Forces 14 118 18 [1,6,17,9,14,11,8,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 9 24 ?_
  decide +kernel

theorem step186251 : Forces 14 118 18 [1,6,0,9,14,11,8,12,4,17,10,3,2] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step184458 : Forces 14 118 17 [1,6,0,9,14,11,8,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180033 : Forces 14 118 16 [1,6,0,9,14,11,8,12,4,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step184458
  decide +kernel

theorem step172049 : Forces 14 118 15 [1,6,0,9,14,11,8,12,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180033
  decide +kernel

theorem step172050 : Forces 14 118 15 [1,6,0,9,0,11,8,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step157112 : Forces 14 118 14 [1,6,0,9,0,11,8,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172048⟩, True.intro⟩, step172049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125632 : Forces 14 118 13 [1,6,0,9,0,11,8,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157112
  decide +kernel

theorem step125633 : Forces 14 118 13 [1,6,0,9,0,11,8,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77564 : Forces 14 118 12 [1,6,0,9,0,11,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125630⟩, True.intro⟩, step125631⟩, True.intro⟩, True.intro⟩, step125632⟩, True.intro⟩, step125633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77565 : Forces 14 118 12 [1,6,0,9,0,0,8,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77566 : Forces 14 118 12 [1,6,0,9,0,0,8,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40391 : Forces 14 118 11 [1,6,0,9,0,0,8,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77562⟩, True.intro⟩, step77563⟩, step77564⟩, True.intro⟩, step77565⟩, True.intro⟩, step77566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21637 : Forces 14 118 10 [1,6,0,9,0,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40386⟩, True.intro⟩, step40387⟩, step40388⟩, True.intro⟩, step40389⟩, True.intro⟩, step40390⟩, step40391⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
