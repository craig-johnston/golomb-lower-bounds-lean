import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43203 : Forces 13 101 9 [1,0,0,0,0,6,0,4,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step152795 : Forces 13 101 11 [1,8,0,0,0,6,0,4,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step328600 : Forces 13 101 13 [1,8,10,0,0,6,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394128 : Forces 13 101 14 [1,8,10,12,0,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394129 : Forces 13 101 14 [1,8,10,12,13,6,0,4,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step394130 : Forces 13 101 14 [1,8,10,12,0,6,13,4,7,0,3,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step394131 : Forces 13 101 14 [1,8,10,12,0,6,0,4,7,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328601 : Forces 13 101 13 [1,8,10,12,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394129⟩, True.intro⟩, step394130⟩, True.intro⟩, True.intro⟩, step394131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328602 : Forces 13 101 13 [1,8,10,0,12,6,0,4,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328603 : Forces 13 101 13 [1,8,10,0,0,6,12,4,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328604 : Forces 13 101 13 [1,8,10,0,0,6,0,4,7,12,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step233575 : Forces 13 101 12 [1,8,10,0,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328601⟩, step328602⟩, True.intro⟩, step328603⟩, True.intro⟩, True.intro⟩, step328604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152796 : Forces 13 101 11 [1,8,10,0,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233575
  decide +kernel

theorem step328605 : Forces 13 101 13 [1,8,0,10,0,6,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394132 : Forces 13 101 14 [1,8,12,10,0,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428262 : Forces 13 101 15 [1,8,12,10,13,6,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428263 : Forces 13 101 15 [1,8,12,10,13,6,14,4,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step428264 : Forces 13 101 15 [1,8,12,10,13,6,0,4,7,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394133 : Forces 13 101 14 [1,8,12,10,13,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428263⟩, True.intro⟩, True.intro⟩, step428264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394134 : Forces 13 101 14 [1,8,12,10,0,6,13,4,7,0,3,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step394135 : Forces 13 101 14 [1,8,12,10,0,6,0,4,7,13,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step328606 : Forces 13 101 13 [1,8,12,10,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394133⟩, True.intro⟩, step394134⟩, True.intro⟩, True.intro⟩, step394135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394136 : Forces 13 101 14 [1,8,0,10,12,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394137 : Forces 13 101 14 [1,8,13,10,12,6,0,4,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step428265 : Forces 13 101 15 [1,8,0,10,12,6,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428266 : Forces 13 101 15 [1,8,14,10,12,6,13,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step428267 : Forces 13 101 15 [1,8,0,10,12,6,13,4,7,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394138 : Forces 13 101 14 [1,8,0,10,12,6,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394139 : Forces 13 101 14 [1,8,0,10,12,6,0,4,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328607 : Forces 13 101 13 [1,8,0,10,12,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394138⟩, True.intro⟩, True.intro⟩, step394139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328608 : Forces 13 101 13 [1,8,0,10,0,6,12,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step328609 : Forces 13 101 13 [1,8,0,10,0,6,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233576 : Forces 13 101 12 [1,8,0,10,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328606⟩, True.intro⟩, step328607⟩, True.intro⟩, step328608⟩, True.intro⟩, True.intro⟩, step328609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152797 : Forces 13 101 11 [1,8,0,10,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233576
  decide +kernel

theorem step328610 : Forces 13 101 13 [1,8,0,0,10,6,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step394140 : Forces 13 101 14 [1,8,12,0,10,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428268 : Forces 13 101 15 [1,8,12,13,10,6,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428269 : Forces 13 101 15 [1,8,12,13,10,6,14,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428270 : Forces 13 101 15 [1,8,12,13,10,6,0,4,7,14,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step394141 : Forces 13 101 14 [1,8,12,13,10,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428269⟩, True.intro⟩, True.intro⟩, step428270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428271 : Forces 13 101 15 [1,8,12,0,10,6,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428272 : Forces 13 101 15 [1,8,12,14,10,6,13,4,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step428273 : Forces 13 101 15 [1,8,12,0,10,6,13,4,7,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394142 : Forces 13 101 14 [1,8,12,0,10,6,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394143 : Forces 13 101 14 [1,8,12,0,10,6,0,4,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step328611 : Forces 13 101 13 [1,8,12,0,10,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394141⟩, True.intro⟩, True.intro⟩, step394142⟩, True.intro⟩, True.intro⟩, step394143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394144 : Forces 13 101 14 [1,8,0,12,10,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394145 : Forces 13 101 14 [1,8,13,12,10,6,0,4,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step428274 : Forces 13 101 15 [1,8,0,12,10,6,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428275 : Forces 13 101 15 [1,8,14,12,10,6,13,4,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step428276 : Forces 13 101 15 [1,8,0,12,10,6,13,4,7,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394146 : Forces 13 101 14 [1,8,0,12,10,6,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394147 : Forces 13 101 14 [1,8,0,12,10,6,0,4,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step328612 : Forces 13 101 13 [1,8,0,12,10,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394146⟩, True.intro⟩, True.intro⟩, step394147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328613 : Forces 13 101 13 [1,8,0,0,10,6,12,4,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328614 : Forces 13 101 13 [1,8,0,0,10,6,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step233577 : Forces 13 101 12 [1,8,0,0,10,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328611⟩, step328612⟩, True.intro⟩, True.intro⟩, step328613⟩, True.intro⟩, True.intro⟩, step328614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152798 : Forces 13 101 11 [1,8,0,0,10,6,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233577
  decide +kernel

theorem step152799 : Forces 13 101 11 [1,8,0,0,0,6,10,4,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step152800 : Forces 13 101 11 [1,8,0,0,0,6,0,4,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step89847 : Forces 13 101 10 [1,8,0,0,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step152795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152796⟩, step152797⟩, step152798⟩, True.intro⟩, step152799⟩, True.intro⟩, True.intro⟩, step152800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43204 : Forces 13 101 9 [1,8,0,0,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89847
  decide +kernel

theorem step89848 : Forces 13 101 10 [1,0,8,0,0,6,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step328615 : Forces 13 101 13 [1,9,8,0,0,6,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394148 : Forces 13 101 14 [1,9,8,12,0,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428277 : Forces 13 101 15 [1,9,8,12,13,6,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428278 : Forces 13 101 15 [1,9,8,12,13,6,14,4,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428279 : Forces 13 101 15 [1,9,8,12,13,6,0,4,7,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394149 : Forces 13 101 14 [1,9,8,12,13,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428278⟩, True.intro⟩, True.intro⟩, step428279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394150 : Forces 13 101 14 [1,9,8,12,0,6,13,4,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394151 : Forces 13 101 14 [1,9,8,12,0,6,0,4,7,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step328616 : Forces 13 101 13 [1,9,8,12,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394149⟩, True.intro⟩, step394150⟩, True.intro⟩, True.intro⟩, step394151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328617 : Forces 13 101 13 [1,9,8,0,12,6,0,4,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328618 : Forces 13 101 13 [1,9,8,0,0,6,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step328619 : Forces 13 101 13 [1,9,8,0,0,6,0,4,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233578 : Forces 13 101 12 [1,9,8,0,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328616⟩, step328617⟩, True.intro⟩, step328618⟩, True.intro⟩, True.intro⟩, step328619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152801 : Forces 13 101 11 [1,9,8,0,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233578
  decide +kernel

theorem step89849 : Forces 13 101 10 [1,9,8,0,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152801
  decide +kernel

theorem step89850 : Forces 13 101 10 [1,0,8,9,0,6,0,4,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e622394818a3162882),(741,p 0x19314918a41324e622314818a3122082),(741,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step89851 : Forces 13 101 10 [1,0,8,0,9,6,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step89852 : Forces 13 101 10 [1,0,8,0,0,6,9,4,7,0,3,2] [] Required := by
  refine priced 10006 [(179,p 0x19314918a40c51c628c4d320831a3082),(714,p 0x64c524629044d1483122082),(893,p 0x529434910830e1882),(178,p 0x10840a1082)] ?_
  decide +kernel

theorem step89853 : Forces 13 101 10 [1,0,8,0,0,6,0,4,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step43205 : Forces 13 101 9 [1,0,8,0,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89849⟩, True.intro⟩, step89850⟩, step89851⟩, True.intro⟩, step89852⟩, True.intro⟩, True.intro⟩, step89853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89854 : Forces 13 101 10 [1,0,0,8,0,6,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step328620 : Forces 13 101 13 [1,9,0,8,0,6,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394152 : Forces 13 101 14 [1,9,12,8,0,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394153 : Forces 13 101 14 [1,9,12,8,13,6,0,4,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step394154 : Forces 13 101 14 [1,9,12,8,0,6,13,4,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step394155 : Forces 13 101 14 [1,9,12,8,0,6,0,4,7,13,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step328621 : Forces 13 101 13 [1,9,12,8,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394153⟩, True.intro⟩, step394154⟩, True.intro⟩, True.intro⟩, step394155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394156 : Forces 13 101 14 [1,9,0,8,12,6,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428280 : Forces 13 101 15 [1,9,13,8,12,6,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428281 : Forces 13 101 15 [1,9,13,8,12,6,14,4,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step428282 : Forces 13 101 15 [1,9,13,8,12,6,0,4,7,14,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step394157 : Forces 13 101 14 [1,9,13,8,12,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428281⟩, True.intro⟩, True.intro⟩, step428282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394158 : Forces 13 101 14 [1,9,0,8,12,6,13,4,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step394159 : Forces 13 101 14 [1,9,0,8,12,6,0,4,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328622 : Forces 13 101 13 [1,9,0,8,12,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394158⟩, True.intro⟩, True.intro⟩, step394159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394160 : Forces 13 101 14 [1,9,0,8,0,6,12,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394161 : Forces 13 101 14 [1,9,13,8,0,6,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step394162 : Forces 13 101 14 [1,9,0,8,13,6,12,4,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step394163 : Forces 13 101 14 [1,9,0,8,0,6,12,4,7,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step328623 : Forces 13 101 13 [1,9,0,8,0,6,12,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step394160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394161⟩, True.intro⟩, step394162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328624 : Forces 13 101 13 [1,9,0,8,0,6,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233579 : Forces 13 101 12 [1,9,0,8,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328621⟩, True.intro⟩, step328622⟩, True.intro⟩, step328623⟩, True.intro⟩, True.intro⟩, step328624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152802 : Forces 13 101 11 [1,9,0,8,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233579
  decide +kernel

theorem step89855 : Forces 13 101 10 [1,9,0,8,0,6,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152802
  decide +kernel

theorem step89856 : Forces 13 101 10 [1,0,9,8,0,6,0,4,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e622394818a3162882),(741,p 0x19314918a41324e622314818a3122082),(741,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step89857 : Forces 13 101 10 [1,0,0,8,9,6,0,4,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89858 : Forces 13 101 10 [1,0,0,8,0,6,9,4,7,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89859 : Forces 13 101 10 [1,0,0,8,0,6,0,4,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step43206 : Forces 13 101 9 [1,0,0,8,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89855⟩, step89856⟩, True.intro⟩, step89857⟩, True.intro⟩, step89858⟩, True.intro⟩, True.intro⟩, step89859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43207 : Forces 13 101 9 [1,0,0,0,8,6,0,4,7,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629231482649cc24e51e6962882),(223,p 0x32629231482649cc24e51a6922082),(222,p 0x32629231482649cc20e51a6922082),(222,p 0x32629231482649cc20e51a5922082),(445,p 0x38a1082)] ?_
  decide +kernel

theorem step43208 : Forces 13 101 9 [1,0,0,0,0,6,8,4,7,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43209 : Forces 13 101 9 [1,0,0,0,0,6,0,4,7,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19332 : Forces 13 101 8 [1,0,0,0,0,6,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step43203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43204⟩, step43205⟩, step43206⟩, step43207⟩, True.intro⟩, step43208⟩, True.intro⟩, True.intro⟩, step43209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43210 : Forces 13 101 9 [1,0,0,0,0,6,0,4,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step233580 : Forces 13 101 12 [1,8,0,0,0,6,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step394164 : Forces 13 101 14 [1,8,11,0,0,6,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step394165 : Forces 13 101 14 [1,8,11,13,0,6,0,4,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98941320e61e3148),(3,p 0x739c294a)] ?_
  decide +kernel

theorem step394166 : Forces 13 101 14 [1,8,11,0,13,6,0,4,0,7,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step394167 : Forces 13 101 14 [1,8,11,0,0,6,13,4,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394168 : Forces 13 101 14 [1,8,11,0,0,6,0,4,13,7,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step328625 : Forces 13 101 13 [1,8,11,0,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394165⟩, step394166⟩, True.intro⟩, step394167⟩, True.intro⟩, step394168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233581 : Forces 13 101 12 [1,8,11,0,0,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328625
  decide +kernel

theorem step394169 : Forces 13 101 14 [1,8,0,11,0,6,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394170 : Forces 13 101 14 [1,8,13,11,0,6,0,4,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98941320e61e3148),(3,p 0x739c294a)] ?_
  decide +kernel

theorem step428283 : Forces 13 101 15 [1,8,0,11,13,6,0,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442988 : Forces 13 101 16 [1,8,14,11,13,6,0,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442989 : Forces 13 101 16 [1,8,14,11,13,6,15,4,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442990 : Forces 13 101 16 [1,8,14,11,13,6,0,4,15,7,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step428284 : Forces 13 101 15 [1,8,14,11,13,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442989⟩, True.intro⟩, step442990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428285 : Forces 13 101 15 [1,8,0,11,13,6,14,4,0,7,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step428286 : Forces 13 101 15 [1,8,0,11,13,6,0,4,14,7,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step394171 : Forces 13 101 14 [1,8,0,11,13,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428285⟩, True.intro⟩, step428286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394172 : Forces 13 101 14 [1,8,0,11,0,6,13,4,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0x32625025271e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step394173 : Forces 13 101 14 [1,8,0,11,0,6,0,4,13,7,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step328626 : Forces 13 101 13 [1,8,0,11,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394170⟩, True.intro⟩, step394171⟩, True.intro⟩, step394172⟩, True.intro⟩, step394173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233582 : Forces 13 101 12 [1,8,0,11,0,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328626
  decide +kernel

theorem step394174 : Forces 13 101 14 [1,8,0,0,11,6,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step428287 : Forces 13 101 15 [1,8,13,0,11,6,0,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442991 : Forces 13 101 16 [1,8,13,14,11,6,0,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442992 : Forces 13 101 16 [1,8,13,14,11,6,15,4,0,7,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step442993 : Forces 13 101 16 [1,8,13,14,11,6,0,4,15,7,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step428288 : Forces 13 101 15 [1,8,13,14,11,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442992⟩, True.intro⟩, step442993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442994 : Forces 13 101 16 [1,8,13,0,11,6,14,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448856 : Forces 13 101 17 [1,8,13,15,11,6,14,4,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448857 : Forces 13 101 17 [1,8,13,15,11,6,14,4,16,7,3,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step442995 : Forces 13 101 16 [1,8,13,15,11,6,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step448856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442996 : Forces 13 101 16 [1,8,13,0,11,6,14,4,15,7,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step428289 : Forces 13 101 15 [1,8,13,0,11,6,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428290 : Forces 13 101 15 [1,8,13,0,11,6,0,4,14,7,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step394175 : Forces 13 101 14 [1,8,13,0,11,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428288⟩, True.intro⟩, True.intro⟩, step428289⟩, True.intro⟩, step428290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428291 : Forces 13 101 15 [1,8,0,13,11,6,0,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442997 : Forces 13 101 16 [1,8,14,13,11,6,0,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442998 : Forces 13 101 16 [1,8,14,13,11,6,15,4,0,7,3,2] [] Required := by
  refine collision 0 4 4 8 36 ?_
  decide +kernel

theorem step442999 : Forces 13 101 16 [1,8,14,13,11,6,0,4,15,7,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step428292 : Forces 13 101 15 [1,8,14,13,11,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442998⟩, True.intro⟩, step442999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428293 : Forces 13 101 15 [1,8,0,13,11,6,14,4,0,7,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step428294 : Forces 13 101 15 [1,8,0,13,11,6,0,4,14,7,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step394176 : Forces 13 101 14 [1,8,0,13,11,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428293⟩, True.intro⟩, step428294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394177 : Forces 13 101 14 [1,8,0,0,11,6,13,4,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step394178 : Forces 13 101 14 [1,8,0,0,11,6,0,4,13,7,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step328627 : Forces 13 101 13 [1,8,0,0,11,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394175⟩, step394176⟩, True.intro⟩, True.intro⟩, step394177⟩, True.intro⟩, step394178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233583 : Forces 13 101 12 [1,8,0,0,11,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328627
  decide +kernel

theorem step233584 : Forces 13 101 12 [1,8,0,0,0,6,11,4,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step233585 : Forces 13 101 12 [1,8,0,0,0,6,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step152803 : Forces 13 101 11 [1,8,0,0,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233581⟩, step233582⟩, step233583⟩, True.intro⟩, step233584⟩, True.intro⟩, step233585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89860 : Forces 13 101 10 [1,8,0,0,0,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152803
  decide +kernel

theorem step43211 : Forces 13 101 9 [1,8,0,0,0,6,0,4,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step89860
  decide +kernel

theorem step89861 : Forces 13 101 10 [1,0,8,0,0,6,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step89862 : Forces 13 101 10 [1,9,8,0,0,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step233586 : Forces 13 101 12 [1,0,8,9,0,6,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233587 : Forces 13 101 12 [1,11,8,9,0,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233588 : Forces 13 101 12 [1,0,8,9,11,6,0,4,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step233589 : Forces 13 101 12 [1,0,8,9,0,6,11,4,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step233590 : Forces 13 101 12 [1,0,8,9,0,6,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step152804 : Forces 13 101 11 [1,0,8,9,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233587⟩, True.intro⟩, True.intro⟩, step233588⟩, True.intro⟩, step233589⟩, True.intro⟩, step233590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89863 : Forces 13 101 10 [1,0,8,9,0,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152804
  decide +kernel

theorem step233591 : Forces 13 101 12 [1,0,8,0,9,6,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step233592 : Forces 13 101 12 [1,11,8,0,9,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step394179 : Forces 13 101 14 [1,0,8,11,9,6,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step394180 : Forces 13 101 14 [1,13,8,11,9,6,0,4,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step394181 : Forces 13 101 14 [1,0,8,11,9,6,13,4,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step394182 : Forces 13 101 14 [1,0,8,11,9,6,0,4,13,7,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step328628 : Forces 13 101 13 [1,0,8,11,9,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394181⟩, True.intro⟩, step394182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233593 : Forces 13 101 12 [1,0,8,11,9,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328628
  decide +kernel

theorem step233594 : Forces 13 101 12 [1,0,8,0,9,6,11,4,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233595 : Forces 13 101 12 [1,0,8,0,9,6,0,4,11,7,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step152805 : Forces 13 101 11 [1,0,8,0,9,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233592⟩, True.intro⟩, step233593⟩, True.intro⟩, True.intro⟩, step233594⟩, True.intro⟩, step233595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89864 : Forces 13 101 10 [1,0,8,0,9,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152805
  decide +kernel

theorem step89865 : Forces 13 101 10 [1,0,8,0,0,6,9,4,0,7,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step89866 : Forces 13 101 10 [1,0,8,0,0,6,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step43212 : Forces 13 101 9 [1,0,8,0,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89862⟩, True.intro⟩, step89863⟩, step89864⟩, True.intro⟩, step89865⟩, True.intro⟩, step89866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89867 : Forces 13 101 10 [1,0,0,8,0,6,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step89868 : Forces 13 101 10 [1,9,0,8,0,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step233596 : Forces 13 101 12 [1,0,9,8,0,6,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233597 : Forces 13 101 12 [1,11,9,8,0,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233598 : Forces 13 101 12 [1,0,9,8,11,6,0,4,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step233599 : Forces 13 101 12 [1,0,9,8,0,6,11,4,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step233600 : Forces 13 101 12 [1,0,9,8,0,6,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step152806 : Forces 13 101 11 [1,0,9,8,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233597⟩, True.intro⟩, True.intro⟩, step233598⟩, True.intro⟩, step233599⟩, True.intro⟩, step233600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89869 : Forces 13 101 10 [1,0,9,8,0,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152806
  decide +kernel

theorem step89870 : Forces 13 101 10 [1,0,0,8,9,6,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e61072873906922082),(1111,p 0x739c38a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step89871 : Forces 13 101 10 [1,0,0,8,0,6,9,4,0,7,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step89872 : Forces 13 101 10 [1,0,0,8,0,6,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step43213 : Forces 13 101 9 [1,0,0,8,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89868⟩, step89869⟩, True.intro⟩, step89870⟩, True.intro⟩, step89871⟩, True.intro⟩, step89872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89873 : Forces 13 101 10 [1,0,0,0,8,6,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step89874 : Forces 13 101 10 [1,9,0,0,8,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step233601 : Forces 13 101 12 [1,0,9,0,8,6,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step233602 : Forces 13 101 12 [1,11,9,0,8,6,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233603 : Forces 13 101 12 [1,0,9,11,8,6,0,4,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca1ce4122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step233604 : Forces 13 101 12 [1,0,9,0,8,6,11,4,0,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0x32625031271293111883162882),(454,p 0x19312812938d14830e1882),(2273,p 0x10840a1082)] ?_
  decide +kernel

theorem step233605 : Forces 13 101 12 [1,0,9,0,8,6,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step152807 : Forces 13 101 11 [1,0,9,0,8,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233602⟩, True.intro⟩, step233603⟩, True.intro⟩, True.intro⟩, step233604⟩, True.intro⟩, step233605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89875 : Forces 13 101 10 [1,0,9,0,8,6,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152807
  decide +kernel

theorem step89876 : Forces 13 101 10 [1,0,0,9,8,6,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e61072873906922082),(1111,p 0x739c38a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step89877 : Forces 13 101 10 [1,0,0,0,8,6,9,4,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c5a4c2525226962882),(2,p 0x1325281638e1882),(2,p 0x1638a1082)] ?_
  decide +kernel

theorem step89878 : Forces 13 101 10 [1,0,0,0,8,6,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step43214 : Forces 13 101 9 [1,0,0,0,8,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89874⟩, step89875⟩, step89876⟩, True.intro⟩, True.intro⟩, step89877⟩, True.intro⟩, step89878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43215 : Forces 13 101 9 [1,0,0,0,0,6,8,4,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step43216 : Forces 13 101 9 [1,0,0,0,0,6,0,4,8,7,3,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step19333 : Forces 13 101 8 [1,0,0,0,0,6,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step43210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43211⟩, step43212⟩, step43213⟩, step43214⟩, True.intro⟩, step43215⟩, True.intro⟩, step43216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19334 : Forces 13 101 8 [1,0,0,0,0,0,6,4,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

end Pure13L101
