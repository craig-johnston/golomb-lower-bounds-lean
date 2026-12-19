import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30380 : Forces 14 118 11 [1,3,0,0,9,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step30381 : Forces 14 118 11 [1,3,10,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56151 : Forces 14 118 12 [1,3,0,10,9,0,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step56152 : Forces 14 118 12 [1,3,11,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96520 : Forces 14 118 13 [1,3,0,10,9,11,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96521 : Forces 14 118 13 [1,3,12,10,9,11,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164188 : Forces 14 118 15 [1,3,0,10,9,11,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164189 : Forces 14 118 15 [1,3,14,10,9,11,12,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step164190 : Forces 14 118 15 [1,3,0,10,9,11,12,14,5,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step164191 : Forces 14 118 15 [1,3,0,10,9,11,12,0,5,14,7,6,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step138305 : Forces 14 118 14 [1,3,0,10,9,11,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164190⟩, True.intro⟩, step164191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96522 : Forces 14 118 13 [1,3,0,10,9,11,12,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138305
  decide +kernel

theorem step164192 : Forces 14 118 15 [1,3,0,10,9,11,0,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164193 : Forces 14 118 15 [1,3,14,10,9,11,0,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181600 : Forces 14 118 17 [1,3,0,10,9,11,14,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181601 : Forces 14 118 17 [1,3,16,10,9,11,14,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step181602 : Forces 14 118 17 [1,3,0,10,9,11,14,12,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175011 : Forces 14 118 16 [1,3,0,10,9,11,14,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164194 : Forces 14 118 15 [1,3,0,10,9,11,14,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175011
  decide +kernel

theorem step164195 : Forces 14 118 15 [1,3,0,10,9,11,0,12,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138306 : Forces 14 118 14 [1,3,0,10,9,11,0,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164194⟩, True.intro⟩, True.intro⟩, step164195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96523 : Forces 14 118 13 [1,3,0,10,9,11,0,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138306
  decide +kernel

theorem step96524 : Forces 14 118 13 [1,3,0,10,9,11,0,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step56153 : Forces 14 118 12 [1,3,0,10,9,11,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96522⟩, step96523⟩, True.intro⟩, step96524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96525 : Forces 14 118 13 [1,3,0,10,9,0,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96526 : Forces 14 118 13 [1,3,12,10,9,0,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164196 : Forces 14 118 15 [1,3,0,10,9,12,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164197 : Forces 14 118 15 [1,3,14,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step164198 : Forces 14 118 15 [1,3,0,10,9,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step164199 : Forces 14 118 15 [1,3,0,10,9,12,11,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138307 : Forces 14 118 14 [1,3,0,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164198⟩, True.intro⟩, step164199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96527 : Forces 14 118 13 [1,3,0,10,9,12,11,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138307
  decide +kernel

theorem step164200 : Forces 14 118 15 [1,3,0,10,9,0,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164201 : Forces 14 118 15 [1,3,14,10,9,0,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164202 : Forces 14 118 15 [1,3,0,10,9,14,11,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164203 : Forces 14 118 15 [1,3,0,10,9,0,11,12,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138308 : Forces 14 118 14 [1,3,0,10,9,0,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164201⟩, True.intro⟩, True.intro⟩, step164202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96528 : Forces 14 118 13 [1,3,0,10,9,0,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138308
  decide +kernel

theorem step96529 : Forces 14 118 13 [1,3,0,10,9,0,11,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step56154 : Forces 14 118 12 [1,3,0,10,9,0,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96526⟩, True.intro⟩, True.intro⟩, step96527⟩, True.intro⟩, step96528⟩, True.intro⟩, step96529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96530 : Forces 14 118 13 [1,3,0,10,9,0,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step96531 : Forces 14 118 13 [1,3,12,10,9,0,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164204 : Forces 14 118 15 [1,3,0,10,9,12,0,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164205 : Forces 14 118 15 [1,3,14,10,9,12,0,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step185234 : Forces 14 118 18 [1,3,0,10,9,12,14,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185235 : Forces 14 118 18 [1,3,17,10,9,12,14,11,5,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step185236 : Forces 14 118 18 [1,3,0,10,9,12,14,11,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181603 : Forces 14 118 17 [1,3,0,10,9,12,14,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175012 : Forces 14 118 16 [1,3,0,10,9,12,14,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181603
  decide +kernel

theorem step164206 : Forces 14 118 15 [1,3,0,10,9,12,14,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175012
  decide +kernel

theorem step164207 : Forces 14 118 15 [1,3,0,10,9,12,0,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138309 : Forces 14 118 14 [1,3,0,10,9,12,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164206⟩, True.intro⟩, True.intro⟩, step164207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96532 : Forces 14 118 13 [1,3,0,10,9,12,0,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138309
  decide +kernel

theorem step164208 : Forces 14 118 15 [1,3,0,10,9,0,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164209 : Forces 14 118 15 [1,3,14,10,9,0,12,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step164210 : Forces 14 118 15 [1,3,0,10,9,14,12,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164211 : Forces 14 118 15 [1,3,0,10,9,0,12,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138310 : Forces 14 118 14 [1,3,0,10,9,0,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164209⟩, True.intro⟩, True.intro⟩, step164210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96533 : Forces 14 118 13 [1,3,0,10,9,0,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138310
  decide +kernel

theorem step96534 : Forces 14 118 13 [1,3,0,10,9,0,0,11,5,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step56155 : Forces 14 118 12 [1,3,0,10,9,0,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96531⟩, True.intro⟩, True.intro⟩, step96532⟩, step96533⟩, True.intro⟩, True.intro⟩, step96534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56156 : Forces 14 118 12 [1,3,0,10,9,0,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step30382 : Forces 14 118 11 [1,3,0,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56152⟩, True.intro⟩, True.intro⟩, step56153⟩, step56154⟩, step56155⟩, True.intro⟩, step56156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56157 : Forces 14 118 12 [1,3,0,0,9,10,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step56158 : Forces 14 118 12 [1,3,11,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96535 : Forces 14 118 13 [1,3,0,11,9,10,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96536 : Forces 14 118 13 [1,3,12,11,9,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164212 : Forces 14 118 15 [1,3,0,11,9,10,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164213 : Forces 14 118 15 [1,3,14,11,9,10,12,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step164214 : Forces 14 118 15 [1,3,0,11,9,10,12,14,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step164215 : Forces 14 118 15 [1,3,0,11,9,10,12,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step138311 : Forces 14 118 14 [1,3,0,11,9,10,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164214⟩, True.intro⟩, step164215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96537 : Forces 14 118 13 [1,3,0,11,9,10,12,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138311
  decide +kernel

theorem step164216 : Forces 14 118 15 [1,3,0,11,9,10,0,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164217 : Forces 14 118 15 [1,3,14,11,9,10,0,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181604 : Forces 14 118 17 [1,3,0,11,9,10,14,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181605 : Forces 14 118 17 [1,3,16,11,9,10,14,12,5,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step181606 : Forces 14 118 17 [1,3,0,11,9,10,14,12,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175013 : Forces 14 118 16 [1,3,0,11,9,10,14,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164218 : Forces 14 118 15 [1,3,0,11,9,10,14,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175013
  decide +kernel

theorem step164219 : Forces 14 118 15 [1,3,0,11,9,10,0,12,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step138312 : Forces 14 118 14 [1,3,0,11,9,10,0,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164218⟩, True.intro⟩, True.intro⟩, step164219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96538 : Forces 14 118 13 [1,3,0,11,9,10,0,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138312
  decide +kernel

theorem step96539 : Forces 14 118 13 [1,3,0,11,9,10,0,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step56159 : Forces 14 118 12 [1,3,0,11,9,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96537⟩, step96538⟩, True.intro⟩, step96539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96540 : Forces 14 118 13 [1,3,0,0,9,10,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96541 : Forces 14 118 13 [1,3,12,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96542 : Forces 14 118 13 [1,3,0,12,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164220 : Forces 14 118 15 [1,3,0,0,9,10,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164221 : Forces 14 118 15 [1,3,14,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164222 : Forces 14 118 15 [1,3,0,14,9,10,11,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step164223 : Forces 14 118 15 [1,3,0,0,9,10,11,12,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step138313 : Forces 14 118 14 [1,3,0,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164221⟩, step164222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96543 : Forces 14 118 13 [1,3,0,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138313
  decide +kernel

theorem step96544 : Forces 14 118 13 [1,3,0,0,9,10,11,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step56160 : Forces 14 118 12 [1,3,0,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96541⟩, step96542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96543⟩, True.intro⟩, step96544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96545 : Forces 14 118 13 [1,3,0,0,9,10,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step96546 : Forces 14 118 13 [1,3,12,0,9,10,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164224 : Forces 14 118 15 [1,3,0,12,9,10,0,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164225 : Forces 14 118 15 [1,3,14,12,9,10,0,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step185237 : Forces 14 118 18 [1,3,0,12,9,10,14,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185238 : Forces 14 118 18 [1,3,17,12,9,10,14,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 33 ?_
  decide +kernel

theorem step185239 : Forces 14 118 18 [1,3,0,12,9,10,14,11,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181607 : Forces 14 118 17 [1,3,0,12,9,10,14,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175014 : Forces 14 118 16 [1,3,0,12,9,10,14,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181607
  decide +kernel

theorem step164226 : Forces 14 118 15 [1,3,0,12,9,10,14,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175014
  decide +kernel

theorem step164227 : Forces 14 118 15 [1,3,0,12,9,10,0,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step138314 : Forces 14 118 14 [1,3,0,12,9,10,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164226⟩, True.intro⟩, True.intro⟩, step164227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96547 : Forces 14 118 13 [1,3,0,12,9,10,0,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138314
  decide +kernel

theorem step164228 : Forces 14 118 15 [1,3,0,0,9,10,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164229 : Forces 14 118 15 [1,3,14,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step164230 : Forces 14 118 15 [1,3,0,14,9,10,12,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step164231 : Forces 14 118 15 [1,3,0,0,9,10,12,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step138315 : Forces 14 118 14 [1,3,0,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164229⟩, step164230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96548 : Forces 14 118 13 [1,3,0,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138315
  decide +kernel

theorem step96549 : Forces 14 118 13 [1,3,0,0,9,10,0,11,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step56161 : Forces 14 118 12 [1,3,0,0,9,10,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96546⟩, step96547⟩, True.intro⟩, True.intro⟩, step96548⟩, True.intro⟩, True.intro⟩, step96549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56162 : Forces 14 118 12 [1,3,0,0,9,10,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step30383 : Forces 14 118 11 [1,3,0,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56158⟩, step56159⟩, True.intro⟩, True.intro⟩, step56160⟩, step56161⟩, True.intro⟩, step56162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56163 : Forces 14 118 12 [1,3,0,0,9,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56164 : Forces 14 118 12 [1,3,11,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96550 : Forces 14 118 13 [1,3,0,11,9,0,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96551 : Forces 14 118 13 [1,3,12,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164232 : Forces 14 118 15 [1,3,0,11,9,12,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164233 : Forces 14 118 15 [1,3,14,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step181608 : Forces 14 118 17 [1,3,0,11,9,12,10,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181609 : Forces 14 118 17 [1,3,16,11,9,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181610 : Forces 14 118 17 [1,3,0,11,9,12,10,14,5,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step175015 : Forces 14 118 16 [1,3,0,11,9,12,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164234 : Forces 14 118 15 [1,3,0,11,9,12,10,14,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175015
  decide +kernel

theorem step164235 : Forces 14 118 15 [1,3,0,11,9,12,10,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138316 : Forces 14 118 14 [1,3,0,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164234⟩, True.intro⟩, step164235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96552 : Forces 14 118 13 [1,3,0,11,9,12,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138316
  decide +kernel

theorem step164236 : Forces 14 118 15 [1,3,0,11,9,0,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164237 : Forces 14 118 15 [1,3,14,11,9,0,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181611 : Forces 14 118 17 [1,3,0,11,9,14,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181612 : Forces 14 118 17 [1,3,16,11,9,14,10,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step181613 : Forces 14 118 17 [1,3,0,11,9,14,10,12,5,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step175016 : Forces 14 118 16 [1,3,0,11,9,14,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164238 : Forces 14 118 15 [1,3,0,11,9,14,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175016
  decide +kernel

theorem step164239 : Forces 14 118 15 [1,3,0,11,9,0,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step138317 : Forces 14 118 14 [1,3,0,11,9,0,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164237⟩, True.intro⟩, True.intro⟩, step164238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96553 : Forces 14 118 13 [1,3,0,11,9,0,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138317
  decide +kernel

theorem step96554 : Forces 14 118 13 [1,3,0,11,9,0,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step56165 : Forces 14 118 12 [1,3,0,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96551⟩, True.intro⟩, True.intro⟩, step96552⟩, True.intro⟩, step96553⟩, True.intro⟩, step96554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96555 : Forces 14 118 13 [1,3,0,0,9,11,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96556 : Forces 14 118 13 [1,3,12,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96557 : Forces 14 118 13 [1,3,0,12,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164240 : Forces 14 118 15 [1,3,0,0,9,11,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164241 : Forces 14 118 15 [1,3,14,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181614 : Forces 14 118 17 [1,3,0,14,9,11,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181615 : Forces 14 118 17 [1,3,16,14,9,11,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step181616 : Forces 14 118 17 [1,3,0,14,9,11,10,12,5,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step175017 : Forces 14 118 16 [1,3,0,14,9,11,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164242 : Forces 14 118 15 [1,3,0,14,9,11,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175017
  decide +kernel

theorem step164243 : Forces 14 118 15 [1,3,0,0,9,11,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step138318 : Forces 14 118 14 [1,3,0,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164241⟩, step164242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96558 : Forces 14 118 13 [1,3,0,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138318
  decide +kernel

theorem step96559 : Forces 14 118 13 [1,3,0,0,9,11,10,0,5,12,7,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step56166 : Forces 14 118 12 [1,3,0,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96556⟩, step96557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96558⟩, True.intro⟩, step96559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96560 : Forces 14 118 13 [1,3,0,0,9,0,10,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step96561 : Forces 14 118 13 [1,3,12,0,9,0,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96562 : Forces 14 118 13 [1,3,0,12,9,0,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step96563 : Forces 14 118 13 [1,3,0,0,9,12,10,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step96564 : Forces 14 118 13 [1,3,0,0,9,0,10,11,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step56167 : Forces 14 118 12 [1,3,0,0,9,0,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96561⟩, step96562⟩, True.intro⟩, step96563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56168 : Forces 14 118 12 [1,3,0,0,9,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30384 : Forces 14 118 11 [1,3,0,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56164⟩, step56165⟩, True.intro⟩, step56166⟩, True.intro⟩, step56167⟩, True.intro⟩, step56168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30385 : Forces 14 118 11 [1,3,0,0,9,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30386 : Forces 14 118 11 [1,3,0,0,9,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16426 : Forces 14 118 10 [1,3,0,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step30380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30381⟩, step30382⟩, True.intro⟩, step30383⟩, step30384⟩, step30385⟩, True.intro⟩, step30386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30387 : Forces 14 118 11 [1,3,0,0,0,9,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30388 : Forces 14 118 11 [1,3,10,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56169 : Forces 14 118 12 [1,3,0,10,0,9,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step56170 : Forces 14 118 12 [1,3,11,10,0,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96565 : Forces 14 118 13 [1,3,0,10,11,9,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96566 : Forces 14 118 13 [1,3,12,10,11,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96567 : Forces 14 118 13 [1,3,0,10,11,9,12,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164244 : Forces 14 118 15 [1,3,0,10,11,9,0,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164245 : Forces 14 118 15 [1,3,14,10,11,9,0,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181617 : Forces 14 118 17 [1,3,0,10,11,9,14,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181618 : Forces 14 118 17 [1,3,16,10,11,9,14,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step181619 : Forces 14 118 17 [1,3,0,10,11,9,14,12,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175018 : Forces 14 118 16 [1,3,0,10,11,9,14,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164246 : Forces 14 118 15 [1,3,0,10,11,9,14,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175018
  decide +kernel

theorem step164247 : Forces 14 118 15 [1,3,0,10,11,9,0,12,5,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step138319 : Forces 14 118 14 [1,3,0,10,11,9,0,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164246⟩, True.intro⟩, True.intro⟩, step164247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96568 : Forces 14 118 13 [1,3,0,10,11,9,0,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138319
  decide +kernel

theorem step96569 : Forces 14 118 13 [1,3,0,10,11,9,0,0,5,12,7,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step56171 : Forces 14 118 12 [1,3,0,10,11,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96567⟩, step96568⟩, True.intro⟩, step96569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96570 : Forces 14 118 13 [1,3,0,10,0,9,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96571 : Forces 14 118 13 [1,3,12,10,0,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164248 : Forces 14 118 15 [1,3,0,10,12,9,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181620 : Forces 14 118 17 [1,3,14,10,12,9,11,0,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181621 : Forces 14 118 17 [1,3,14,10,12,9,11,16,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step181622 : Forces 14 118 17 [1,3,14,10,12,9,11,0,5,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step175019 : Forces 14 118 16 [1,3,14,10,12,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181621⟩, True.intro⟩, step181622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164249 : Forces 14 118 15 [1,3,14,10,12,9,11,0,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175019
  decide +kernel

theorem step181623 : Forces 14 118 17 [1,3,0,10,12,9,11,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181624 : Forces 14 118 17 [1,3,16,10,12,9,11,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181625 : Forces 14 118 17 [1,3,0,10,12,9,11,14,5,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step175020 : Forces 14 118 16 [1,3,0,10,12,9,11,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164250 : Forces 14 118 15 [1,3,0,10,12,9,11,14,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175020
  decide +kernel

theorem step164251 : Forces 14 118 15 [1,3,0,10,12,9,11,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138320 : Forces 14 118 14 [1,3,0,10,12,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164250⟩, True.intro⟩, step164251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96572 : Forces 14 118 13 [1,3,0,10,12,9,11,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138320
  decide +kernel

theorem step164252 : Forces 14 118 15 [1,3,0,10,0,9,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164253 : Forces 14 118 15 [1,3,14,10,0,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164254 : Forces 14 118 15 [1,3,0,10,14,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164255 : Forces 14 118 15 [1,3,0,10,0,9,11,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step138321 : Forces 14 118 14 [1,3,0,10,0,9,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164253⟩, True.intro⟩, step164254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96573 : Forces 14 118 13 [1,3,0,10,0,9,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138321
  decide +kernel

theorem step96574 : Forces 14 118 13 [1,3,0,10,0,9,11,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56172 : Forces 14 118 12 [1,3,0,10,0,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96571⟩, True.intro⟩, step96572⟩, True.intro⟩, True.intro⟩, step96573⟩, True.intro⟩, step96574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96575 : Forces 14 118 13 [1,3,0,10,0,9,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step96576 : Forces 14 118 13 [1,3,12,10,0,9,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164256 : Forces 14 118 15 [1,3,0,10,12,9,0,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164257 : Forces 14 118 15 [1,3,14,10,12,9,0,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step185240 : Forces 14 118 18 [1,3,0,10,12,9,14,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185241 : Forces 14 118 18 [1,3,17,10,12,9,14,11,5,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step185242 : Forces 14 118 18 [1,3,0,10,12,9,14,11,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181626 : Forces 14 118 17 [1,3,0,10,12,9,14,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175021 : Forces 14 118 16 [1,3,0,10,12,9,14,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181626
  decide +kernel

theorem step164258 : Forces 14 118 15 [1,3,0,10,12,9,14,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175021
  decide +kernel

theorem step164259 : Forces 14 118 15 [1,3,0,10,12,9,0,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138322 : Forces 14 118 14 [1,3,0,10,12,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164258⟩, True.intro⟩, True.intro⟩, step164259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96577 : Forces 14 118 13 [1,3,0,10,12,9,0,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138322
  decide +kernel

theorem step164260 : Forces 14 118 15 [1,3,0,10,0,9,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164261 : Forces 14 118 15 [1,3,14,10,0,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step164262 : Forces 14 118 15 [1,3,0,10,14,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164263 : Forces 14 118 15 [1,3,0,10,0,9,12,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step138323 : Forces 14 118 14 [1,3,0,10,0,9,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164261⟩, True.intro⟩, step164262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96578 : Forces 14 118 13 [1,3,0,10,0,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138323
  decide +kernel

theorem step96579 : Forces 14 118 13 [1,3,0,10,0,9,0,11,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step56173 : Forces 14 118 12 [1,3,0,10,0,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96576⟩, True.intro⟩, step96577⟩, True.intro⟩, step96578⟩, True.intro⟩, True.intro⟩, step96579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56174 : Forces 14 118 12 [1,3,0,10,0,9,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30389 : Forces 14 118 11 [1,3,0,10,0,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56170⟩, True.intro⟩, step56171⟩, True.intro⟩, step56172⟩, step56173⟩, True.intro⟩, step56174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56175 : Forces 14 118 12 [1,3,0,0,10,9,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step56176 : Forces 14 118 12 [1,3,11,0,10,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96580 : Forces 14 118 13 [1,3,0,11,10,9,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96581 : Forces 14 118 13 [1,3,12,11,10,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96582 : Forces 14 118 13 [1,3,0,11,10,9,12,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164264 : Forces 14 118 15 [1,3,0,11,10,9,0,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164265 : Forces 14 118 15 [1,3,14,11,10,9,0,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181627 : Forces 14 118 17 [1,3,0,11,10,9,14,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181628 : Forces 14 118 17 [1,3,16,11,10,9,14,12,5,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step181629 : Forces 14 118 17 [1,3,0,11,10,9,14,12,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175022 : Forces 14 118 16 [1,3,0,11,10,9,14,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164266 : Forces 14 118 15 [1,3,0,11,10,9,14,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175022
  decide +kernel

theorem step164267 : Forces 14 118 15 [1,3,0,11,10,9,0,12,5,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step138324 : Forces 14 118 14 [1,3,0,11,10,9,0,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164266⟩, True.intro⟩, True.intro⟩, step164267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96583 : Forces 14 118 13 [1,3,0,11,10,9,0,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138324
  decide +kernel

theorem step96584 : Forces 14 118 13 [1,3,0,11,10,9,0,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step56177 : Forces 14 118 12 [1,3,0,11,10,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96582⟩, step96583⟩, True.intro⟩, step96584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96585 : Forces 14 118 13 [1,3,0,0,10,9,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96586 : Forces 14 118 13 [1,3,12,0,10,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164268 : Forces 14 118 15 [1,3,0,12,10,9,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164269 : Forces 14 118 15 [1,3,14,12,10,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step164270 : Forces 14 118 15 [1,3,0,12,10,9,11,14,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step164271 : Forces 14 118 15 [1,3,0,12,10,9,11,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step138325 : Forces 14 118 14 [1,3,0,12,10,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164270⟩, True.intro⟩, step164271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96587 : Forces 14 118 13 [1,3,0,12,10,9,11,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138325
  decide +kernel

theorem step164272 : Forces 14 118 15 [1,3,0,0,10,9,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164273 : Forces 14 118 15 [1,3,14,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181630 : Forces 14 118 17 [1,3,0,14,10,9,11,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181631 : Forces 14 118 17 [1,3,16,14,10,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step181632 : Forces 14 118 17 [1,3,0,14,10,9,11,12,5,16,7,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step175023 : Forces 14 118 16 [1,3,0,14,10,9,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164274 : Forces 14 118 15 [1,3,0,14,10,9,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175023
  decide +kernel

theorem step164275 : Forces 14 118 15 [1,3,0,0,10,9,11,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step138326 : Forces 14 118 14 [1,3,0,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164273⟩, step164274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96588 : Forces 14 118 13 [1,3,0,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138326
  decide +kernel

theorem step96589 : Forces 14 118 13 [1,3,0,0,10,9,11,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step56178 : Forces 14 118 12 [1,3,0,0,10,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96586⟩, step96587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96588⟩, True.intro⟩, step96589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96590 : Forces 14 118 13 [1,3,0,0,10,9,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step96591 : Forces 14 118 13 [1,3,12,0,10,9,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164276 : Forces 14 118 15 [1,3,0,12,10,9,0,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164277 : Forces 14 118 15 [1,3,14,12,10,9,0,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step185243 : Forces 14 118 18 [1,3,0,12,10,9,14,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185244 : Forces 14 118 18 [1,3,17,12,10,9,14,11,5,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step185245 : Forces 14 118 18 [1,3,0,12,10,9,14,11,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181633 : Forces 14 118 17 [1,3,0,12,10,9,14,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175024 : Forces 14 118 16 [1,3,0,12,10,9,14,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181633
  decide +kernel

theorem step164278 : Forces 14 118 15 [1,3,0,12,10,9,14,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175024
  decide +kernel

theorem step164279 : Forces 14 118 15 [1,3,0,12,10,9,0,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step138327 : Forces 14 118 14 [1,3,0,12,10,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164278⟩, True.intro⟩, True.intro⟩, step164279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96592 : Forces 14 118 13 [1,3,0,12,10,9,0,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138327
  decide +kernel

theorem step164280 : Forces 14 118 15 [1,3,0,0,10,9,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164281 : Forces 14 118 15 [1,3,14,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step185246 : Forces 14 118 18 [1,3,0,14,10,9,12,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185247 : Forces 14 118 18 [1,3,17,14,10,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step185248 : Forces 14 118 18 [1,3,0,14,10,9,12,11,5,17,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step181634 : Forces 14 118 17 [1,3,0,14,10,9,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175025 : Forces 14 118 16 [1,3,0,14,10,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181634
  decide +kernel

theorem step164282 : Forces 14 118 15 [1,3,0,14,10,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175025
  decide +kernel

theorem step164283 : Forces 14 118 15 [1,3,0,0,10,9,12,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step138328 : Forces 14 118 14 [1,3,0,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164281⟩, step164282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96593 : Forces 14 118 13 [1,3,0,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138328
  decide +kernel

theorem step96594 : Forces 14 118 13 [1,3,0,0,10,9,0,11,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step56179 : Forces 14 118 12 [1,3,0,0,10,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96591⟩, step96592⟩, True.intro⟩, True.intro⟩, step96593⟩, True.intro⟩, True.intro⟩, step96594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56180 : Forces 14 118 12 [1,3,0,0,10,9,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step30390 : Forces 14 118 11 [1,3,0,0,10,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56176⟩, step56177⟩, True.intro⟩, True.intro⟩, step56178⟩, step56179⟩, True.intro⟩, step56180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56181 : Forces 14 118 12 [1,3,0,0,0,9,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step56182 : Forces 14 118 12 [1,3,11,0,0,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96595 : Forces 14 118 13 [1,3,0,11,0,9,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96596 : Forces 14 118 13 [1,3,12,11,0,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164284 : Forces 14 118 15 [1,3,0,11,12,9,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181635 : Forces 14 118 17 [1,3,14,11,12,9,10,0,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181636 : Forces 14 118 17 [1,3,14,11,12,9,10,16,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step181637 : Forces 14 118 17 [1,3,14,11,12,9,10,0,5,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step175026 : Forces 14 118 16 [1,3,14,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181636⟩, True.intro⟩, step181637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164285 : Forces 14 118 15 [1,3,14,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175026
  decide +kernel

theorem step164286 : Forces 14 118 15 [1,3,0,11,12,9,10,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step164287 : Forces 14 118 15 [1,3,0,11,12,9,10,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138329 : Forces 14 118 14 [1,3,0,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164286⟩, True.intro⟩, step164287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96597 : Forces 14 118 13 [1,3,0,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138329
  decide +kernel

theorem step164288 : Forces 14 118 15 [1,3,0,11,0,9,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164289 : Forces 14 118 15 [1,3,14,11,0,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181638 : Forces 14 118 17 [1,3,0,11,14,9,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181639 : Forces 14 118 17 [1,3,16,11,14,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step181640 : Forces 14 118 17 [1,3,0,11,14,9,10,12,5,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175027 : Forces 14 118 16 [1,3,0,11,14,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164290 : Forces 14 118 15 [1,3,0,11,14,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175027
  decide +kernel

theorem step164291 : Forces 14 118 15 [1,3,0,11,0,9,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step138330 : Forces 14 118 14 [1,3,0,11,0,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164289⟩, True.intro⟩, step164290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96598 : Forces 14 118 13 [1,3,0,11,0,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138330
  decide +kernel

theorem step96599 : Forces 14 118 13 [1,3,0,11,0,9,10,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step56183 : Forces 14 118 12 [1,3,0,11,0,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96596⟩, True.intro⟩, step96597⟩, True.intro⟩, True.intro⟩, step96598⟩, True.intro⟩, step96599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96600 : Forces 14 118 13 [1,3,0,0,11,9,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96601 : Forces 14 118 13 [1,3,12,0,11,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164292 : Forces 14 118 15 [1,3,0,12,11,9,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164293 : Forces 14 118 15 [1,3,14,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step164294 : Forces 14 118 15 [1,3,0,12,11,9,10,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step164295 : Forces 14 118 15 [1,3,0,12,11,9,10,0,5,14,7,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step138331 : Forces 14 118 14 [1,3,0,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164294⟩, True.intro⟩, step164295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96602 : Forces 14 118 13 [1,3,0,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138331
  decide +kernel

theorem step164296 : Forces 14 118 15 [1,3,0,0,11,9,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164297 : Forces 14 118 15 [1,3,14,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181641 : Forces 14 118 17 [1,3,0,14,11,9,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181642 : Forces 14 118 17 [1,3,16,14,11,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181643 : Forces 14 118 17 [1,3,0,14,11,9,10,12,5,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175028 : Forces 14 118 16 [1,3,0,14,11,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164298 : Forces 14 118 15 [1,3,0,14,11,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175028
  decide +kernel

theorem step164299 : Forces 14 118 15 [1,3,0,0,11,9,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step138332 : Forces 14 118 14 [1,3,0,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164297⟩, step164298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96603 : Forces 14 118 13 [1,3,0,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138332
  decide +kernel

theorem step96604 : Forces 14 118 13 [1,3,0,0,11,9,10,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step56184 : Forces 14 118 12 [1,3,0,0,11,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96601⟩, step96602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96603⟩, True.intro⟩, step96604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96605 : Forces 14 118 13 [1,3,0,0,0,9,10,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96606 : Forces 14 118 13 [1,3,12,0,0,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164300 : Forces 14 118 15 [1,3,0,12,0,9,10,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164301 : Forces 14 118 15 [1,3,14,12,0,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step164302 : Forces 14 118 15 [1,3,0,12,14,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step164303 : Forces 14 118 15 [1,3,0,12,0,9,10,11,5,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step138333 : Forces 14 118 14 [1,3,0,12,0,9,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164301⟩, True.intro⟩, step164302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96607 : Forces 14 118 13 [1,3,0,12,0,9,10,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138333
  decide +kernel

theorem step96608 : Forces 14 118 13 [1,3,0,0,12,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step96609 : Forces 14 118 13 [1,3,0,0,0,9,10,11,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step56185 : Forces 14 118 12 [1,3,0,0,0,9,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96606⟩, step96607⟩, step96608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56186 : Forces 14 118 12 [1,3,0,0,0,9,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step30391 : Forces 14 118 11 [1,3,0,0,0,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56182⟩, step56183⟩, step56184⟩, True.intro⟩, True.intro⟩, step56185⟩, True.intro⟩, step56186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30392 : Forces 14 118 11 [1,3,0,0,0,9,0,10,5,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30393 : Forces 14 118 11 [1,3,0,0,0,9,0,0,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16427 : Forces 14 118 10 [1,3,0,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step30387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30388⟩, step30389⟩, step30390⟩, True.intro⟩, step30391⟩, step30392⟩, True.intro⟩, step30393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
