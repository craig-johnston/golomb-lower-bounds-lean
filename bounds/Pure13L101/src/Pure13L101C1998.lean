import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96878 : Forces 13 101 10 [3,1,0,6,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step96879 : Forces 13 101 10 [3,1,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step161982 : Forces 13 101 11 [3,1,0,6,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step161983 : Forces 13 101 11 [3,1,10,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step247126 : Forces 13 101 12 [3,1,0,6,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247127 : Forces 13 101 12 [3,1,11,6,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step247128 : Forces 13 101 12 [3,1,0,6,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step247129 : Forces 13 101 12 [3,1,0,6,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step343381 : Forces 13 101 13 [3,1,0,6,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343382 : Forces 13 101 13 [3,1,12,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step401197 : Forces 13 101 14 [3,1,0,6,9,10,12,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401198 : Forces 13 101 14 [3,1,13,6,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step401199 : Forces 13 101 14 [3,1,0,6,9,10,12,8,13,11,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step343383 : Forces 13 101 13 [3,1,0,6,9,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step401197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401200 : Forces 13 101 14 [3,1,0,6,9,10,0,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401201 : Forces 13 101 14 [3,1,13,6,9,10,0,8,12,11,5,2] [] Required := by
  refine collision 2 5 8 11 28 ?_
  decide +kernel

theorem step401202 : Forces 13 101 14 [3,1,0,6,9,10,13,8,12,11,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step343384 : Forces 13 101 13 [3,1,0,6,9,10,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step401200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247130 : Forces 13 101 12 [3,1,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step343381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343383⟩, True.intro⟩, step343384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161984 : Forces 13 101 11 [3,1,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247128⟩, True.intro⟩, step247129⟩, step247130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247131 : Forces 13 101 12 [3,1,0,6,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247132 : Forces 13 101 12 [3,1,11,6,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step343385 : Forces 13 101 13 [3,1,0,6,9,11,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343386 : Forces 13 101 13 [3,1,12,6,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step343387 : Forces 13 101 13 [3,1,0,6,9,11,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step401203 : Forces 13 101 14 [3,1,0,6,9,11,10,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401204 : Forces 13 101 14 [3,1,13,6,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step401205 : Forces 13 101 14 [3,1,0,6,9,11,10,8,13,12,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step343388 : Forces 13 101 13 [3,1,0,6,9,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step401203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247133 : Forces 13 101 12 [3,1,0,6,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step343385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343387⟩, step343388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343389 : Forces 13 101 13 [3,1,0,6,9,0,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343390 : Forces 13 101 13 [3,1,12,6,9,0,10,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step401206 : Forces 13 101 14 [3,1,0,6,9,12,10,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401207 : Forces 13 101 14 [3,1,13,6,9,12,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step401208 : Forces 13 101 14 [3,1,0,6,9,12,10,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step343391 : Forces 13 101 13 [3,1,0,6,9,12,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step401206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343392 : Forces 13 101 13 [3,1,0,6,9,0,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247134 : Forces 13 101 12 [3,1,0,6,9,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step343389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343390⟩, True.intro⟩, True.intro⟩, step343391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247135 : Forces 13 101 12 [3,1,0,6,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step161985 : Forces 13 101 11 [3,1,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247132⟩, True.intro⟩, True.intro⟩, step247133⟩, True.intro⟩, True.intro⟩, step247134⟩, step247135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247136 : Forces 13 101 12 [3,1,0,6,9,0,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247137 : Forces 13 101 12 [3,1,11,6,9,0,0,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step343393 : Forces 13 101 13 [3,1,0,6,9,11,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343394 : Forces 13 101 13 [3,1,12,6,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343395 : Forces 13 101 13 [3,1,0,6,9,11,12,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step401209 : Forces 13 101 14 [3,1,0,6,9,11,0,8,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401210 : Forces 13 101 14 [3,1,13,6,9,11,0,8,10,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step430979 : Forces 13 101 15 [3,1,0,6,9,11,13,8,10,12,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step430980 : Forces 13 101 15 [3,1,14,6,9,11,13,8,10,12,5,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step401211 : Forces 13 101 14 [3,1,0,6,9,11,13,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step430979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343396 : Forces 13 101 13 [3,1,0,6,9,11,0,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step401209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247138 : Forces 13 101 12 [3,1,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step343393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343395⟩, True.intro⟩, True.intro⟩, step343396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343397 : Forces 13 101 13 [3,1,0,6,9,0,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343398 : Forces 13 101 13 [3,1,12,6,9,0,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step401212 : Forces 13 101 14 [3,1,0,6,9,12,11,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401213 : Forces 13 101 14 [3,1,13,6,9,12,11,8,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step401214 : Forces 13 101 14 [3,1,0,6,9,12,11,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step343399 : Forces 13 101 13 [3,1,0,6,9,12,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step401212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343400 : Forces 13 101 13 [3,1,0,6,9,0,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247139 : Forces 13 101 12 [3,1,0,6,9,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step343397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343398⟩, True.intro⟩, True.intro⟩, step343399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247140 : Forces 13 101 12 [3,1,0,6,9,0,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step161986 : Forces 13 101 11 [3,1,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247137⟩, True.intro⟩, True.intro⟩, step247138⟩, step247139⟩, True.intro⟩, True.intro⟩, step247140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161987 : Forces 13 101 11 [3,1,0,6,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96880 : Forces 13 101 10 [3,1,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step161982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161983⟩, True.intro⟩, True.intro⟩, step161984⟩, step161985⟩, True.intro⟩, step161986⟩, step161987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161988 : Forces 13 101 11 [3,1,0,6,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161989 : Forces 13 101 11 [3,1,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step247141 : Forces 13 101 12 [3,1,0,6,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247142 : Forces 13 101 12 [3,1,11,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step247143 : Forces 13 101 12 [3,1,0,6,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step247144 : Forces 13 101 12 [3,1,0,6,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step247145 : Forces 13 101 12 [3,1,0,6,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step161990 : Forces 13 101 11 [3,1,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247143⟩, True.intro⟩, step247144⟩, step247145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247146 : Forces 13 101 12 [3,1,0,6,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247147 : Forces 13 101 12 [3,1,11,6,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step343401 : Forces 13 101 13 [3,1,0,6,11,9,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343402 : Forces 13 101 13 [3,1,12,6,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step343403 : Forces 13 101 13 [3,1,0,6,11,9,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step343404 : Forces 13 101 13 [3,1,0,6,11,9,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247148 : Forces 13 101 12 [3,1,0,6,11,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step343401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343403⟩, step343404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247149 : Forces 13 101 12 [3,1,0,6,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247150 : Forces 13 101 12 [3,1,0,6,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step161991 : Forces 13 101 11 [3,1,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247147⟩, True.intro⟩, step247148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247149⟩, step247150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247151 : Forces 13 101 12 [3,1,0,6,0,9,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247152 : Forces 13 101 12 [3,1,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step343405 : Forces 13 101 13 [3,1,0,6,11,9,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343406 : Forces 13 101 13 [3,1,12,6,11,9,0,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343407 : Forces 13 101 13 [3,1,0,6,11,9,12,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step343408 : Forces 13 101 13 [3,1,0,6,11,9,0,8,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247153 : Forces 13 101 12 [3,1,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step343405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343407⟩, True.intro⟩, True.intro⟩, step343408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343409 : Forces 13 101 13 [3,1,0,6,0,9,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343410 : Forces 13 101 13 [3,1,12,6,0,9,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343411 : Forces 13 101 13 [3,1,0,6,12,9,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step343412 : Forces 13 101 13 [3,1,0,6,0,9,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247154 : Forces 13 101 12 [3,1,0,6,0,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step343409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343410⟩, True.intro⟩, step343411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247155 : Forces 13 101 12 [3,1,0,6,0,9,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step161992 : Forces 13 101 11 [3,1,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247152⟩, True.intro⟩, step247153⟩, True.intro⟩, step247154⟩, True.intro⟩, True.intro⟩, step247155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247156 : Forces 13 101 12 [3,1,0,6,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247157 : Forces 13 101 12 [3,1,11,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step247158 : Forces 13 101 12 [3,1,0,6,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step343413 : Forces 13 101 13 [3,1,0,6,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343414 : Forces 13 101 13 [3,1,12,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step401215 : Forces 13 101 14 [3,1,0,6,12,9,11,8,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401216 : Forces 13 101 14 [3,1,13,6,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401217 : Forces 13 101 14 [3,1,0,6,12,9,11,8,13,10,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step343415 : Forces 13 101 13 [3,1,0,6,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step401215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343416 : Forces 13 101 13 [3,1,0,6,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step247159 : Forces 13 101 12 [3,1,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step343413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343414⟩, True.intro⟩, step343415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343417 : Forces 13 101 13 [3,1,0,6,0,9,0,8,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343418 : Forces 13 101 13 [3,1,12,6,0,9,0,8,11,10,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step343419 : Forces 13 101 13 [3,1,0,6,12,9,0,8,11,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step343420 : Forces 13 101 13 [3,1,0,6,0,9,12,8,11,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step247160 : Forces 13 101 12 [3,1,0,6,0,9,0,8,11,10,5,2] [] Required := by
  refine splitGap ?_ step343417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343418⟩, True.intro⟩, step343419⟩, True.intro⟩, step343420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161993 : Forces 13 101 11 [3,1,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step247156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247157⟩, True.intro⟩, step247158⟩, True.intro⟩, step247159⟩, True.intro⟩, step247160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96881 : Forces 13 101 10 [3,1,0,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step161988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161989⟩, True.intro⟩, step161990⟩, True.intro⟩, step161991⟩, True.intro⟩, step161992⟩, step161993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161994 : Forces 13 101 11 [3,1,0,6,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step161995 : Forces 13 101 11 [3,1,10,6,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step247161 : Forces 13 101 12 [3,1,0,6,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247162 : Forces 13 101 12 [3,1,11,6,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step343421 : Forces 13 101 13 [3,1,0,6,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343422 : Forces 13 101 13 [3,1,12,6,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step343423 : Forces 13 101 13 [3,1,0,6,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step343424 : Forces 13 101 13 [3,1,0,6,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247163 : Forces 13 101 12 [3,1,0,6,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step343421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343423⟩, step343424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343425 : Forces 13 101 13 [3,1,0,6,10,0,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343426 : Forces 13 101 13 [3,1,12,6,10,0,9,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step343427 : Forces 13 101 13 [3,1,0,6,10,12,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343428 : Forces 13 101 13 [3,1,0,6,10,0,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247164 : Forces 13 101 12 [3,1,0,6,10,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step343425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343426⟩, True.intro⟩, True.intro⟩, step343427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247165 : Forces 13 101 12 [3,1,0,6,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step161996 : Forces 13 101 11 [3,1,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247162⟩, True.intro⟩, True.intro⟩, step247163⟩, True.intro⟩, True.intro⟩, step247164⟩, step247165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247166 : Forces 13 101 12 [3,1,0,6,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247167 : Forces 13 101 12 [3,1,11,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step247168 : Forces 13 101 12 [3,1,0,6,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step247169 : Forces 13 101 12 [3,1,0,6,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step343429 : Forces 13 101 13 [3,1,0,6,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343430 : Forces 13 101 13 [3,1,12,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343431 : Forces 13 101 13 [3,1,0,6,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step401218 : Forces 13 101 14 [3,1,0,6,0,10,9,8,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401219 : Forces 13 101 14 [3,1,13,6,0,10,9,8,12,11,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step401220 : Forces 13 101 14 [3,1,0,6,13,10,9,8,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step343432 : Forces 13 101 13 [3,1,0,6,0,10,9,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step401218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401219⟩, True.intro⟩, step401220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247170 : Forces 13 101 12 [3,1,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step343429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343430⟩, True.intro⟩, step343431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161997 : Forces 13 101 11 [3,1,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247167⟩, True.intro⟩, step247168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247169⟩, step247170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247171 : Forces 13 101 12 [3,1,0,6,0,0,9,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step247172 : Forces 13 101 12 [3,1,11,6,0,0,9,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step247173 : Forces 13 101 12 [3,1,0,6,11,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step343433 : Forces 13 101 13 [3,1,0,6,0,11,9,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343434 : Forces 13 101 13 [3,1,12,6,0,11,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step343435 : Forces 13 101 13 [3,1,0,6,12,11,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step343436 : Forces 13 101 13 [3,1,0,6,0,11,9,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247174 : Forces 13 101 12 [3,1,0,6,0,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step343433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343434⟩, True.intro⟩, step343435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247175 : Forces 13 101 12 [3,1,0,6,0,0,9,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step161998 : Forces 13 101 11 [3,1,0,6,0,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247172⟩, True.intro⟩, step247173⟩, step247174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161999 : Forces 13 101 11 [3,1,0,6,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96882 : Forces 13 101 10 [3,1,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step161994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161995⟩, True.intro⟩, step161996⟩, step161997⟩, True.intro⟩, True.intro⟩, step161998⟩, step161999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162000 : Forces 13 101 11 [3,1,0,6,0,0,0,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step162001 : Forces 13 101 11 [3,1,10,6,0,0,0,8,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step247176 : Forces 13 101 12 [3,1,0,6,10,0,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247177 : Forces 13 101 12 [3,1,11,6,10,0,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step343437 : Forces 13 101 13 [3,1,0,6,10,11,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343438 : Forces 13 101 13 [3,1,12,6,10,11,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step401221 : Forces 13 101 14 [3,1,0,6,10,11,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401222 : Forces 13 101 14 [3,1,13,6,10,11,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step401223 : Forces 13 101 14 [3,1,0,6,10,11,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step343439 : Forces 13 101 13 [3,1,0,6,10,11,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343440 : Forces 13 101 13 [3,1,0,6,10,11,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247178 : Forces 13 101 12 [3,1,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step343437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343439⟩, True.intro⟩, True.intro⟩, step343440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343441 : Forces 13 101 13 [3,1,0,6,10,0,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step343442 : Forces 13 101 13 [3,1,12,6,10,0,11,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step343443 : Forces 13 101 13 [3,1,0,6,10,12,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343444 : Forces 13 101 13 [3,1,0,6,10,0,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247179 : Forces 13 101 12 [3,1,0,6,10,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step343441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343442⟩, True.intro⟩, True.intro⟩, step343443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247180 : Forces 13 101 12 [3,1,0,6,10,0,0,8,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162002 : Forces 13 101 11 [3,1,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step247176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247177⟩, True.intro⟩, True.intro⟩, step247178⟩, step247179⟩, True.intro⟩, True.intro⟩, step247180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247181 : Forces 13 101 12 [3,1,0,6,0,10,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247182 : Forces 13 101 12 [3,1,11,6,0,10,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step247183 : Forces 13 101 12 [3,1,0,6,11,10,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step343445 : Forces 13 101 13 [3,1,0,6,0,10,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343446 : Forces 13 101 13 [3,1,12,6,0,10,11,8,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step343447 : Forces 13 101 13 [3,1,0,6,12,10,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step343448 : Forces 13 101 13 [3,1,0,6,0,10,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247184 : Forces 13 101 12 [3,1,0,6,0,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step343445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343446⟩, True.intro⟩, step343447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343449 : Forces 13 101 13 [3,1,0,6,0,10,0,8,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343450 : Forces 13 101 13 [3,1,12,6,0,10,0,8,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step343451 : Forces 13 101 13 [3,1,0,6,12,10,0,8,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step343452 : Forces 13 101 13 [3,1,0,6,0,10,12,8,9,11,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247185 : Forces 13 101 12 [3,1,0,6,0,10,0,8,9,11,5,2] [] Required := by
  refine splitGap ?_ step343449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343450⟩, True.intro⟩, step343451⟩, True.intro⟩, step343452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162003 : Forces 13 101 11 [3,1,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step247181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247182⟩, True.intro⟩, step247183⟩, True.intro⟩, step247184⟩, True.intro⟩, True.intro⟩, step247185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247186 : Forces 13 101 12 [3,1,0,6,0,0,10,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step247187 : Forces 13 101 12 [3,1,11,6,0,0,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step247188 : Forces 13 101 12 [3,1,0,6,11,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step343453 : Forces 13 101 13 [3,1,0,6,0,11,10,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step343454 : Forces 13 101 13 [3,1,12,6,0,11,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step343455 : Forces 13 101 13 [3,1,0,6,12,11,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step343456 : Forces 13 101 13 [3,1,0,6,0,11,10,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247189 : Forces 13 101 12 [3,1,0,6,0,11,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step343453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343454⟩, True.intro⟩, step343455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247190 : Forces 13 101 12 [3,1,0,6,0,0,10,8,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162004 : Forces 13 101 11 [3,1,0,6,0,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step247186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247187⟩, True.intro⟩, step247188⟩, step247189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162005 : Forces 13 101 11 [3,1,0,6,0,0,0,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step96883 : Forces 13 101 10 [3,1,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step162000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162001⟩, True.intro⟩, step162002⟩, step162003⟩, step162004⟩, True.intro⟩, True.intro⟩, step162005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162006 : Forces 13 101 11 [3,1,0,6,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162007 : Forces 13 101 11 [3,1,10,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step162008 : Forces 13 101 11 [3,1,0,6,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step247191 : Forces 13 101 12 [3,1,0,6,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247192 : Forces 13 101 12 [3,1,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step343457 : Forces 13 101 13 [3,1,0,6,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343458 : Forces 13 101 13 [3,1,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401224 : Forces 13 101 14 [3,1,0,6,11,10,12,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401225 : Forces 13 101 14 [3,1,13,6,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401226 : Forces 13 101 14 [3,1,0,6,11,10,12,8,13,9,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step343459 : Forces 13 101 13 [3,1,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step401224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343460 : Forces 13 101 13 [3,1,0,6,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step247193 : Forces 13 101 12 [3,1,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step343457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343459⟩, True.intro⟩, step343460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343461 : Forces 13 101 13 [3,1,0,6,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343462 : Forces 13 101 13 [3,1,12,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401227 : Forces 13 101 14 [3,1,0,6,12,10,11,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401228 : Forces 13 101 14 [3,1,13,6,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401229 : Forces 13 101 14 [3,1,0,6,12,10,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step343463 : Forces 13 101 13 [3,1,0,6,12,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step401227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343464 : Forces 13 101 13 [3,1,0,6,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step247194 : Forces 13 101 12 [3,1,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step343461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343462⟩, True.intro⟩, step343463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343465 : Forces 13 101 13 [3,1,0,6,0,10,0,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step343466 : Forces 13 101 13 [3,1,12,6,0,10,0,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343467 : Forces 13 101 13 [3,1,0,6,12,10,0,8,11,9,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step343468 : Forces 13 101 13 [3,1,0,6,0,10,12,8,11,9,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247195 : Forces 13 101 12 [3,1,0,6,0,10,0,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step343465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343466⟩, True.intro⟩, step343467⟩, True.intro⟩, step343468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162009 : Forces 13 101 11 [3,1,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step247191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247192⟩, True.intro⟩, step247193⟩, True.intro⟩, step247194⟩, True.intro⟩, step247195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247196 : Forces 13 101 12 [3,1,0,6,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step247197 : Forces 13 101 12 [3,1,11,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step343469 : Forces 13 101 13 [3,1,0,6,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343470 : Forces 13 101 13 [3,1,12,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401230 : Forces 13 101 14 [3,1,0,6,11,12,10,8,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401231 : Forces 13 101 14 [3,1,13,6,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401232 : Forces 13 101 14 [3,1,0,6,11,12,10,8,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step343471 : Forces 13 101 13 [3,1,0,6,11,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step401230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401233 : Forces 13 101 14 [3,1,0,6,11,0,10,8,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401234 : Forces 13 101 14 [3,1,13,6,11,0,10,8,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401235 : Forces 13 101 14 [3,1,0,6,11,13,10,8,12,9,5,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step343472 : Forces 13 101 13 [3,1,0,6,11,0,10,8,12,9,5,2] [] Required := by
  refine splitGap ?_ step401233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401234⟩, True.intro⟩, True.intro⟩, step401235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247198 : Forces 13 101 12 [3,1,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step343469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343470⟩, True.intro⟩, True.intro⟩, step343471⟩, True.intro⟩, True.intro⟩, step343472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343473 : Forces 13 101 13 [3,1,0,6,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343474 : Forces 13 101 13 [3,1,12,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343475 : Forces 13 101 13 [3,1,0,6,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step343476 : Forces 13 101 13 [3,1,0,6,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step247199 : Forces 13 101 12 [3,1,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step343473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343474⟩, True.intro⟩, step343475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343477 : Forces 13 101 13 [3,1,0,6,0,0,10,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step343478 : Forces 13 101 13 [3,1,12,6,0,0,10,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step343479 : Forces 13 101 13 [3,1,0,6,12,0,10,8,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step343480 : Forces 13 101 13 [3,1,0,6,0,12,10,8,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step247200 : Forces 13 101 12 [3,1,0,6,0,0,10,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step343477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343478⟩, True.intro⟩, step343479⟩, step343480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162010 : Forces 13 101 11 [3,1,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step247196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247197⟩, True.intro⟩, step247198⟩, step247199⟩, True.intro⟩, True.intro⟩, step247200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162011 : Forces 13 101 11 [3,1,0,6,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step96884 : Forces 13 101 10 [3,1,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step162006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162007⟩, True.intro⟩, step162008⟩, step162009⟩, step162010⟩, True.intro⟩, step162011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47196 : Forces 13 101 9 [3,1,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step96878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96879⟩, True.intro⟩, step96880⟩, step96881⟩, step96882⟩, True.intro⟩, step96883⟩, step96884⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
