import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65349 : Forces 13 101 10 [1,6,0,0,8,4,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step120208 : Forces 13 101 11 [1,6,9,0,8,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step120209 : Forces 13 101 11 [1,6,9,10,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step120210 : Forces 13 101 11 [1,6,9,0,8,4,10,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step191353 : Forces 13 101 12 [1,6,9,0,8,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step191354 : Forces 13 101 12 [1,6,9,11,8,4,0,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191355 : Forces 13 101 12 [1,6,9,0,8,4,11,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step363195 : Forces 13 101 14 [1,6,9,0,8,4,0,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363196 : Forces 13 101 14 [1,6,9,13,8,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step411190 : Forces 13 101 15 [1,6,9,0,8,4,13,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411191 : Forces 13 101 15 [1,6,9,14,8,4,13,10,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step411192 : Forces 13 101 15 [1,6,9,0,8,4,13,10,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363197 : Forces 13 101 14 [1,6,9,0,8,4,13,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step411190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363198 : Forces 13 101 14 [1,6,9,0,8,4,0,10,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279355 : Forces 13 101 13 [1,6,9,0,8,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step363195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363196⟩, True.intro⟩, True.intro⟩, step363197⟩, True.intro⟩, True.intro⟩, step363198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191356 : Forces 13 101 12 [1,6,9,0,8,4,0,10,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279355
  decide +kernel

theorem step191357 : Forces 13 101 12 [1,6,9,0,8,4,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120211 : Forces 13 101 11 [1,6,9,0,8,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191354⟩, True.intro⟩, True.intro⟩, step191355⟩, True.intro⟩, step191356⟩, step191357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191358 : Forces 13 101 12 [1,6,9,0,8,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191359 : Forces 13 101 12 [1,6,9,11,8,4,0,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step191360 : Forces 13 101 12 [1,6,9,0,8,4,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step363199 : Forces 13 101 14 [1,6,9,0,8,4,0,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363200 : Forces 13 101 14 [1,6,9,13,8,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step411193 : Forces 13 101 15 [1,6,9,0,8,4,13,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411194 : Forces 13 101 15 [1,6,9,14,8,4,13,11,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step411195 : Forces 13 101 15 [1,6,9,0,8,4,13,11,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363201 : Forces 13 101 14 [1,6,9,0,8,4,13,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363202 : Forces 13 101 14 [1,6,9,0,8,4,0,11,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279356 : Forces 13 101 13 [1,6,9,0,8,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step363199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363200⟩, True.intro⟩, True.intro⟩, step363201⟩, True.intro⟩, True.intro⟩, step363202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191361 : Forces 13 101 12 [1,6,9,0,8,4,0,11,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279356
  decide +kernel

theorem step191362 : Forces 13 101 12 [1,6,9,0,8,4,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120212 : Forces 13 101 11 [1,6,9,0,8,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191359⟩, True.intro⟩, True.intro⟩, step191360⟩, step191361⟩, True.intro⟩, step191362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120213 : Forces 13 101 11 [1,6,9,0,8,4,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65350 : Forces 13 101 10 [1,6,9,0,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120209⟩, True.intro⟩, True.intro⟩, step120210⟩, step120211⟩, step120212⟩, step120213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120214 : Forces 13 101 11 [1,6,0,9,8,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step120215 : Forces 13 101 11 [1,6,10,9,8,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step191363 : Forces 13 101 12 [1,6,0,9,8,4,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191364 : Forces 13 101 12 [1,6,11,9,8,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step191365 : Forces 13 101 12 [1,6,0,9,8,4,10,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step363203 : Forces 13 101 14 [1,6,0,9,8,4,10,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363204 : Forces 13 101 14 [1,6,13,9,8,4,10,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step435419 : Forces 13 101 16 [1,6,0,9,8,4,10,13,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435420 : Forces 13 101 16 [1,6,15,9,8,4,10,13,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step435421 : Forces 13 101 16 [1,6,0,9,8,4,10,13,11,15,2,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step411196 : Forces 13 101 15 [1,6,0,9,8,4,10,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step435419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363205 : Forces 13 101 14 [1,6,0,9,8,4,10,13,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411196
  decide +kernel

theorem step363206 : Forces 13 101 14 [1,6,0,9,8,4,10,0,11,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step279357 : Forces 13 101 13 [1,6,0,9,8,4,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363205⟩, True.intro⟩, step363206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191366 : Forces 13 101 12 [1,6,0,9,8,4,10,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279357
  decide +kernel

theorem step191367 : Forces 13 101 12 [1,6,0,9,8,4,10,0,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a6420e1c318818c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step120216 : Forces 13 101 11 [1,6,0,9,8,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191365⟩, step191366⟩, step191367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191368 : Forces 13 101 12 [1,6,0,9,8,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191369 : Forces 13 101 12 [1,6,11,9,8,4,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step191370 : Forces 13 101 12 [1,6,0,9,8,4,11,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step191371 : Forces 13 101 12 [1,6,0,9,8,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step191372 : Forces 13 101 12 [1,6,0,9,8,4,0,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step120217 : Forces 13 101 11 [1,6,0,9,8,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191370⟩, True.intro⟩, step191371⟩, step191372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191373 : Forces 13 101 12 [1,6,0,9,8,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191374 : Forces 13 101 12 [1,6,11,9,8,4,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step363207 : Forces 13 101 14 [1,6,0,9,8,4,11,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363208 : Forces 13 101 14 [1,6,13,9,8,4,11,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step363209 : Forces 13 101 14 [1,6,0,9,8,4,11,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363210 : Forces 13 101 14 [1,6,0,9,8,4,11,0,10,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279358 : Forces 13 101 13 [1,6,0,9,8,4,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363209⟩, True.intro⟩, step363210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191375 : Forces 13 101 12 [1,6,0,9,8,4,11,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279358
  decide +kernel

theorem step191376 : Forces 13 101 12 [1,6,0,9,8,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step191377 : Forces 13 101 12 [1,6,0,9,8,4,0,0,10,11,2,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step120218 : Forces 13 101 11 [1,6,0,9,8,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191375⟩, step191376⟩, True.intro⟩, step191377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120219 : Forces 13 101 11 [1,6,0,9,8,4,0,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65351 : Forces 13 101 10 [1,6,0,9,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120216⟩, step120217⟩, step120218⟩, step120219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120220 : Forces 13 101 11 [1,6,0,0,8,4,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step120221 : Forces 13 101 11 [1,6,10,0,8,4,9,0,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174c84202108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step191378 : Forces 13 101 12 [1,6,0,10,8,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191379 : Forces 13 101 12 [1,6,11,10,8,4,9,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step411197 : Forces 13 101 15 [1,6,0,10,8,4,9,11,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step411198 : Forces 13 101 15 [1,6,14,10,8,4,9,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step435422 : Forces 13 101 16 [1,6,0,10,8,4,9,11,14,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435423 : Forces 13 101 16 [1,6,15,10,8,4,9,11,14,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step435424 : Forces 13 101 16 [1,6,0,10,8,4,9,11,14,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step411199 : Forces 13 101 15 [1,6,0,10,8,4,9,11,14,0,2,3] [] Required := by
  refine splitGap ?_ step435422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411200 : Forces 13 101 15 [1,6,0,10,8,4,9,11,0,14,2,3] [] Required := by
  refine priced 3 [(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step363211 : Forces 13 101 14 [1,6,0,10,8,4,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step411197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411199⟩, step411200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279359 : Forces 13 101 13 [1,6,0,10,8,4,9,11,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363211
  decide +kernel

theorem step191380 : Forces 13 101 12 [1,6,0,10,8,4,9,11,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279359
  decide +kernel

theorem step411201 : Forces 13 101 15 [1,6,0,10,8,4,9,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411202 : Forces 13 101 15 [1,6,14,10,8,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step435425 : Forces 13 101 16 [1,6,0,10,8,4,9,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435426 : Forces 13 101 16 [1,6,15,10,8,4,9,14,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step435427 : Forces 13 101 16 [1,6,0,10,8,4,9,14,11,15,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step411203 : Forces 13 101 15 [1,6,0,10,8,4,9,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step435425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435428 : Forces 13 101 16 [1,6,0,10,8,4,9,0,11,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435429 : Forces 13 101 16 [1,6,15,10,8,4,9,0,11,14,2,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step449530 : Forces 13 101 18 [1,6,0,10,8,4,9,15,11,14,2,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449531 : Forces 13 101 18 [1,6,17,10,8,4,9,15,11,14,2,3] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step445645 : Forces 13 101 17 [1,6,0,10,8,4,9,15,11,14,2,3] [] Required := by
  refine splitGap ?_ step449530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435430 : Forces 13 101 16 [1,6,0,10,8,4,9,15,11,14,2,3] [] Required := by
  refine advance 9 11 ?_ step445645
  decide +kernel

theorem step411204 : Forces 13 101 15 [1,6,0,10,8,4,9,0,11,14,2,3] [] Required := by
  refine splitGap ?_ step435428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363212 : Forces 13 101 14 [1,6,0,10,8,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411203⟩, True.intro⟩, step411204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279360 : Forces 13 101 13 [1,6,0,10,8,4,9,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363212
  decide +kernel

theorem step191381 : Forces 13 101 12 [1,6,0,10,8,4,9,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279360
  decide +kernel

theorem step191382 : Forces 13 101 12 [1,6,0,10,8,4,9,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120222 : Forces 13 101 11 [1,6,0,10,8,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191380⟩, step191381⟩, step191382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191383 : Forces 13 101 12 [1,6,0,0,8,4,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step191384 : Forces 13 101 12 [1,6,11,0,8,4,9,10,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step191385 : Forces 13 101 12 [1,6,0,11,8,4,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step191386 : Forces 13 101 12 [1,6,0,0,8,4,9,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step191387 : Forces 13 101 12 [1,6,0,0,8,4,9,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120223 : Forces 13 101 11 [1,6,0,0,8,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191384⟩, step191385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191386⟩, step191387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191388 : Forces 13 101 12 [1,6,0,0,8,4,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411205 : Forces 13 101 15 [1,6,11,0,8,4,9,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435431 : Forces 13 101 16 [1,6,11,14,8,4,9,0,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435432 : Forces 13 101 16 [1,6,11,14,8,4,9,15,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step435433 : Forces 13 101 16 [1,6,11,14,8,4,9,0,10,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411206 : Forces 13 101 15 [1,6,11,14,8,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step435431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435432⟩, True.intro⟩, step435433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435434 : Forces 13 101 16 [1,6,11,0,8,4,9,14,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435435 : Forces 13 101 16 [1,6,11,15,8,4,9,14,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step435436 : Forces 13 101 16 [1,6,11,0,8,4,9,14,10,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411207 : Forces 13 101 15 [1,6,11,0,8,4,9,14,10,0,2,3] [] Required := by
  refine splitGap ?_ step435434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411208 : Forces 13 101 15 [1,6,11,0,8,4,9,0,10,14,2,3] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step363213 : Forces 13 101 14 [1,6,11,0,8,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411207⟩, True.intro⟩, step411208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279361 : Forces 13 101 13 [1,6,11,0,8,4,9,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363213
  decide +kernel

theorem step191389 : Forces 13 101 12 [1,6,11,0,8,4,9,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279361
  decide +kernel

theorem step411209 : Forces 13 101 15 [1,6,0,11,8,4,9,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411210 : Forces 13 101 15 [1,6,14,11,8,4,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step411211 : Forces 13 101 15 [1,6,0,11,8,4,9,14,10,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step411212 : Forces 13 101 15 [1,6,0,11,8,4,9,0,10,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step363214 : Forces 13 101 14 [1,6,0,11,8,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411211⟩, True.intro⟩, step411212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279362 : Forces 13 101 13 [1,6,0,11,8,4,9,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363214
  decide +kernel

theorem step191390 : Forces 13 101 12 [1,6,0,11,8,4,9,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279362
  decide +kernel

theorem step191391 : Forces 13 101 12 [1,6,0,0,8,4,9,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step191392 : Forces 13 101 12 [1,6,0,0,8,4,9,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120224 : Forces 13 101 11 [1,6,0,0,8,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191389⟩, step191390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191391⟩, True.intro⟩, step191392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120225 : Forces 13 101 11 [1,6,0,0,8,4,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65352 : Forces 13 101 10 [1,6,0,0,8,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120221⟩, step120222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120223⟩, step120224⟩, step120225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120226 : Forces 13 101 11 [1,6,0,0,8,4,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step191393 : Forces 13 101 12 [1,6,10,0,8,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step191394 : Forces 13 101 12 [1,6,10,11,8,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step363215 : Forces 13 101 14 [1,6,10,0,8,4,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step363216 : Forces 13 101 14 [1,6,10,13,8,4,11,9,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411213 : Forces 13 101 15 [1,6,10,0,8,4,11,9,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411214 : Forces 13 101 15 [1,6,10,14,8,4,11,9,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step411215 : Forces 13 101 15 [1,6,10,0,8,4,11,9,13,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363217 : Forces 13 101 14 [1,6,10,0,8,4,11,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step411213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363218 : Forces 13 101 14 [1,6,10,0,8,4,11,9,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279363 : Forces 13 101 13 [1,6,10,0,8,4,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step363215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363217⟩, step363218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191395 : Forces 13 101 12 [1,6,10,0,8,4,11,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279363
  decide +kernel

theorem step363219 : Forces 13 101 14 [1,6,10,0,8,4,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411216 : Forces 13 101 15 [1,6,10,13,8,4,0,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411217 : Forces 13 101 15 [1,6,10,13,8,4,14,9,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step411218 : Forces 13 101 15 [1,6,10,13,8,4,0,9,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363220 : Forces 13 101 14 [1,6,10,13,8,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411217⟩, True.intro⟩, True.intro⟩, step411218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363221 : Forces 13 101 14 [1,6,10,0,8,4,13,9,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step411219 : Forces 13 101 15 [1,6,10,0,8,4,0,9,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step411220 : Forces 13 101 15 [1,6,10,14,8,4,0,9,11,13,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step411221 : Forces 13 101 15 [1,6,10,0,8,4,14,9,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step363222 : Forces 13 101 14 [1,6,10,0,8,4,0,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step411219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411220⟩, True.intro⟩, True.intro⟩, step411221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279364 : Forces 13 101 13 [1,6,10,0,8,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363220⟩, True.intro⟩, True.intro⟩, step363221⟩, True.intro⟩, True.intro⟩, step363222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191396 : Forces 13 101 12 [1,6,10,0,8,4,0,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279364
  decide +kernel

theorem step191397 : Forces 13 101 12 [1,6,10,0,8,4,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120227 : Forces 13 101 11 [1,6,10,0,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191394⟩, True.intro⟩, True.intro⟩, step191395⟩, True.intro⟩, step191396⟩, step191397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191398 : Forces 13 101 12 [1,6,0,10,8,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191399 : Forces 13 101 12 [1,6,11,10,8,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step363223 : Forces 13 101 14 [1,6,0,10,8,4,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363224 : Forces 13 101 14 [1,6,13,10,8,4,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step363225 : Forces 13 101 14 [1,6,0,10,8,4,11,9,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step363226 : Forces 13 101 14 [1,6,0,10,8,4,11,9,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279365 : Forces 13 101 13 [1,6,0,10,8,4,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step363223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363225⟩, step363226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191400 : Forces 13 101 12 [1,6,0,10,8,4,11,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279365
  decide +kernel

theorem step363227 : Forces 13 101 14 [1,6,0,10,8,4,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363228 : Forces 13 101 14 [1,6,13,10,8,4,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363229 : Forces 13 101 14 [1,6,0,10,8,4,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step363230 : Forces 13 101 14 [1,6,0,10,8,4,0,9,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279366 : Forces 13 101 13 [1,6,0,10,8,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363229⟩, True.intro⟩, True.intro⟩, step363230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191401 : Forces 13 101 12 [1,6,0,10,8,4,0,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279366
  decide +kernel

theorem step411222 : Forces 13 101 15 [1,6,0,10,8,4,0,9,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435437 : Forces 13 101 16 [1,6,14,10,8,4,0,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435438 : Forces 13 101 16 [1,6,14,10,8,4,15,9,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step435439 : Forces 13 101 16 [1,6,14,10,8,4,0,9,15,11,2,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step411223 : Forces 13 101 15 [1,6,14,10,8,4,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step435437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435438⟩, True.intro⟩, step435439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411224 : Forces 13 101 15 [1,6,0,10,8,4,14,9,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step435440 : Forces 13 101 16 [1,6,0,10,8,4,0,9,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435441 : Forces 13 101 16 [1,6,15,10,8,4,0,9,14,11,2,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step435442 : Forces 13 101 16 [1,6,0,10,8,4,15,9,14,11,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step411225 : Forces 13 101 15 [1,6,0,10,8,4,0,9,14,11,2,3] [] Required := by
  refine splitGap ?_ step435440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363231 : Forces 13 101 14 [1,6,0,10,8,4,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step411222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411224⟩, True.intro⟩, step411225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279367 : Forces 13 101 13 [1,6,0,10,8,4,0,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363231
  decide +kernel

theorem step191402 : Forces 13 101 12 [1,6,0,10,8,4,0,9,0,11,2,3] [] Required := by
  refine advance 4 6 ?_ step279367
  decide +kernel

theorem step120228 : Forces 13 101 11 [1,6,0,10,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191400⟩, True.intro⟩, step191401⟩, step191402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191403 : Forces 13 101 12 [1,6,0,0,8,4,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step363232 : Forces 13 101 14 [1,6,11,0,8,4,10,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step363233 : Forces 13 101 14 [1,6,11,13,8,4,10,9,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step363234 : Forces 13 101 14 [1,6,11,0,8,4,10,9,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363235 : Forces 13 101 14 [1,6,11,0,8,4,10,9,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279368 : Forces 13 101 13 [1,6,11,0,8,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step363232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363234⟩, step363235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191404 : Forces 13 101 12 [1,6,11,0,8,4,10,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279368
  decide +kernel

theorem step191405 : Forces 13 101 12 [1,6,0,11,8,4,10,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step363236 : Forces 13 101 14 [1,6,0,0,8,4,10,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363237 : Forces 13 101 14 [1,6,13,0,8,4,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step435443 : Forces 13 101 16 [1,6,0,13,8,4,10,9,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435444 : Forces 13 101 16 [1,6,15,13,8,4,10,9,11,0,2,3] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step435445 : Forces 13 101 16 [1,6,0,13,8,4,10,9,11,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step411226 : Forces 13 101 15 [1,6,0,13,8,4,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step435443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363238 : Forces 13 101 14 [1,6,0,13,8,4,10,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411226
  decide +kernel

theorem step363239 : Forces 13 101 14 [1,6,0,0,8,4,10,9,11,13,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step279369 : Forces 13 101 13 [1,6,0,0,8,4,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363237⟩, step363238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191406 : Forces 13 101 12 [1,6,0,0,8,4,10,9,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279369
  decide +kernel

theorem step191407 : Forces 13 101 12 [1,6,0,0,8,4,10,9,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0xc92940d1c318818c2),(2,p 0x992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step120229 : Forces 13 101 11 [1,6,0,0,8,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191404⟩, step191405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191406⟩, step191407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191408 : Forces 13 101 12 [1,6,0,0,8,4,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step363240 : Forces 13 101 14 [1,6,11,0,8,4,0,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411227 : Forces 13 101 15 [1,6,11,13,8,4,0,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411228 : Forces 13 101 15 [1,6,11,13,8,4,14,9,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step411229 : Forces 13 101 15 [1,6,11,13,8,4,0,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363241 : Forces 13 101 14 [1,6,11,13,8,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step411227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411228⟩, True.intro⟩, True.intro⟩, step411229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363242 : Forces 13 101 14 [1,6,11,0,8,4,13,9,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step363243 : Forces 13 101 14 [1,6,11,0,8,4,0,9,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279370 : Forces 13 101 13 [1,6,11,0,8,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step363240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363241⟩, True.intro⟩, True.intro⟩, step363242⟩, True.intro⟩, True.intro⟩, step363243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191409 : Forces 13 101 12 [1,6,11,0,8,4,0,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279370
  decide +kernel

theorem step191410 : Forces 13 101 12 [1,6,0,11,8,4,0,9,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step363244 : Forces 13 101 14 [1,6,0,0,8,4,11,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363245 : Forces 13 101 14 [1,6,13,0,8,4,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step411230 : Forces 13 101 15 [1,6,0,13,8,4,11,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411231 : Forces 13 101 15 [1,6,14,13,8,4,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step411232 : Forces 13 101 15 [1,6,0,13,8,4,11,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363246 : Forces 13 101 14 [1,6,0,13,8,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step411230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363247 : Forces 13 101 14 [1,6,0,0,8,4,11,9,10,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279371 : Forces 13 101 13 [1,6,0,0,8,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step363244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363245⟩, step363246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191411 : Forces 13 101 12 [1,6,0,0,8,4,11,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279371
  decide +kernel

theorem step411233 : Forces 13 101 15 [1,6,0,0,8,4,0,9,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step411234 : Forces 13 101 15 [1,6,14,0,8,4,0,9,10,11,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step411235 : Forces 13 101 15 [1,6,0,14,8,4,0,9,10,11,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step411236 : Forces 13 101 15 [1,6,0,0,8,4,14,9,10,11,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step363248 : Forces 13 101 14 [1,6,0,0,8,4,0,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step411233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411234⟩, step411235⟩, True.intro⟩, True.intro⟩, step411236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279372 : Forces 13 101 13 [1,6,0,0,8,4,0,9,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363248
  decide +kernel

theorem step191412 : Forces 13 101 12 [1,6,0,0,8,4,0,9,10,11,2,3] [] Required := by
  refine advance 4 6 ?_ step279372
  decide +kernel

theorem step120230 : Forces 13 101 11 [1,6,0,0,8,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step191408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191409⟩, step191410⟩, True.intro⟩, True.intro⟩, step191411⟩, True.intro⟩, True.intro⟩, step191412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120231 : Forces 13 101 11 [1,6,0,0,8,4,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65353 : Forces 13 101 10 [1,6,0,0,8,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120227⟩, step120228⟩, True.intro⟩, True.intro⟩, step120229⟩, True.intro⟩, step120230⟩, step120231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120232 : Forces 13 101 11 [1,6,0,0,8,4,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step191413 : Forces 13 101 12 [1,6,10,0,8,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191414 : Forces 13 101 12 [1,6,10,11,8,4,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0x19314932992730939439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step363249 : Forces 13 101 14 [1,6,10,0,8,4,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363250 : Forces 13 101 14 [1,6,10,13,8,4,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411237 : Forces 13 101 15 [1,6,10,0,8,4,11,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411238 : Forces 13 101 15 [1,6,10,14,8,4,11,13,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step411239 : Forces 13 101 15 [1,6,10,0,8,4,11,13,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363251 : Forces 13 101 14 [1,6,10,0,8,4,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step411237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363252 : Forces 13 101 14 [1,6,10,0,8,4,11,0,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279373 : Forces 13 101 13 [1,6,10,0,8,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363251⟩, True.intro⟩, step363252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191415 : Forces 13 101 12 [1,6,10,0,8,4,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279373
  decide +kernel

theorem step363253 : Forces 13 101 14 [1,6,10,0,8,4,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411240 : Forces 13 101 15 [1,6,10,13,8,4,0,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411241 : Forces 13 101 15 [1,6,10,13,8,4,14,11,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step411242 : Forces 13 101 15 [1,6,10,13,8,4,0,11,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363254 : Forces 13 101 14 [1,6,10,13,8,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step411240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411241⟩, True.intro⟩, True.intro⟩, step411242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363255 : Forces 13 101 14 [1,6,10,0,8,4,13,11,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step411243 : Forces 13 101 15 [1,6,10,0,8,4,0,11,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step411244 : Forces 13 101 15 [1,6,10,14,8,4,0,11,9,13,2,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step411245 : Forces 13 101 15 [1,6,10,0,8,4,14,11,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step363256 : Forces 13 101 14 [1,6,10,0,8,4,0,11,9,13,2,3] [] Required := by
  refine splitGap ?_ step411243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411244⟩, True.intro⟩, True.intro⟩, step411245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279374 : Forces 13 101 13 [1,6,10,0,8,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363254⟩, True.intro⟩, True.intro⟩, step363255⟩, True.intro⟩, True.intro⟩, step363256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191416 : Forces 13 101 12 [1,6,10,0,8,4,0,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279374
  decide +kernel

theorem step191417 : Forces 13 101 12 [1,6,10,0,8,4,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120233 : Forces 13 101 11 [1,6,10,0,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191414⟩, True.intro⟩, True.intro⟩, step191415⟩, step191416⟩, True.intro⟩, step191417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191418 : Forces 13 101 12 [1,6,0,10,8,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191419 : Forces 13 101 12 [1,6,11,10,8,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step363257 : Forces 13 101 14 [1,6,0,10,8,4,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363258 : Forces 13 101 14 [1,6,13,10,8,4,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363259 : Forces 13 101 14 [1,6,0,10,8,4,11,13,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step363260 : Forces 13 101 14 [1,6,0,10,8,4,11,0,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279375 : Forces 13 101 13 [1,6,0,10,8,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363259⟩, True.intro⟩, step363260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191420 : Forces 13 101 12 [1,6,0,10,8,4,11,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279375
  decide +kernel

theorem step363261 : Forces 13 101 14 [1,6,0,10,8,4,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363262 : Forces 13 101 14 [1,6,13,10,8,4,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step411246 : Forces 13 101 15 [1,6,0,10,8,4,13,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411247 : Forces 13 101 15 [1,6,14,10,8,4,13,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411248 : Forces 13 101 15 [1,6,0,10,8,4,13,11,9,14,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step363263 : Forces 13 101 14 [1,6,0,10,8,4,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step411246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363264 : Forces 13 101 14 [1,6,0,10,8,4,0,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279376 : Forces 13 101 13 [1,6,0,10,8,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363263⟩, True.intro⟩, True.intro⟩, step363264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191421 : Forces 13 101 12 [1,6,0,10,8,4,0,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279376
  decide +kernel

theorem step191422 : Forces 13 101 12 [1,6,0,10,8,4,0,0,9,11,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step120234 : Forces 13 101 11 [1,6,0,10,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191420⟩, step191421⟩, True.intro⟩, step191422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191423 : Forces 13 101 12 [1,6,0,0,8,4,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step363265 : Forces 13 101 14 [1,6,11,0,8,4,10,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435446 : Forces 13 101 16 [1,6,11,13,8,4,10,0,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435447 : Forces 13 101 16 [1,6,11,13,8,4,10,15,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step435448 : Forces 13 101 16 [1,6,11,13,8,4,10,0,9,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411249 : Forces 13 101 15 [1,6,11,13,8,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step435446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435447⟩, True.intro⟩, step435448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363266 : Forces 13 101 14 [1,6,11,13,8,4,10,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step411249
  decide +kernel

theorem step363267 : Forces 13 101 14 [1,6,11,0,8,4,10,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363268 : Forces 13 101 14 [1,6,11,0,8,4,10,0,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279377 : Forces 13 101 13 [1,6,11,0,8,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363267⟩, True.intro⟩, step363268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191424 : Forces 13 101 12 [1,6,11,0,8,4,10,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279377
  decide +kernel

theorem step363269 : Forces 13 101 14 [1,6,0,11,8,4,10,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363270 : Forces 13 101 14 [1,6,13,11,8,4,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step363271 : Forces 13 101 14 [1,6,0,11,8,4,10,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363272 : Forces 13 101 14 [1,6,0,11,8,4,10,0,9,13,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step279378 : Forces 13 101 13 [1,6,0,11,8,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363271⟩, True.intro⟩, step363272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191425 : Forces 13 101 12 [1,6,0,11,8,4,10,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279378
  decide +kernel

theorem step363273 : Forces 13 101 14 [1,6,0,0,8,4,10,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363274 : Forces 13 101 14 [1,6,13,0,8,4,10,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363275 : Forces 13 101 14 [1,6,0,13,8,4,10,11,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step363276 : Forces 13 101 14 [1,6,0,0,8,4,10,11,9,13,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step279379 : Forces 13 101 13 [1,6,0,0,8,4,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363274⟩, step363275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191426 : Forces 13 101 12 [1,6,0,0,8,4,10,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279379
  decide +kernel

theorem step191427 : Forces 13 101 12 [1,6,0,0,8,4,10,0,9,11,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step120235 : Forces 13 101 11 [1,6,0,0,8,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191424⟩, step191425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191426⟩, True.intro⟩, step191427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191428 : Forces 13 101 12 [1,6,0,0,8,4,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step363277 : Forces 13 101 14 [1,6,11,0,8,4,0,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411250 : Forces 13 101 15 [1,6,11,13,8,4,0,10,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411251 : Forces 13 101 15 [1,6,11,13,8,4,14,10,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step411252 : Forces 13 101 15 [1,6,11,13,8,4,0,10,9,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step363278 : Forces 13 101 14 [1,6,11,13,8,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step411250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411251⟩, True.intro⟩, True.intro⟩, step411252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363279 : Forces 13 101 14 [1,6,11,0,8,4,13,10,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step363280 : Forces 13 101 14 [1,6,11,0,8,4,0,10,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279380 : Forces 13 101 13 [1,6,11,0,8,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363278⟩, True.intro⟩, True.intro⟩, step363279⟩, True.intro⟩, True.intro⟩, step363280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191429 : Forces 13 101 12 [1,6,11,0,8,4,0,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279380
  decide +kernel

theorem step191430 : Forces 13 101 12 [1,6,0,11,8,4,0,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step363281 : Forces 13 101 14 [1,6,0,0,8,4,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363282 : Forces 13 101 14 [1,6,13,0,8,4,11,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363283 : Forces 13 101 14 [1,6,0,13,8,4,11,10,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step363284 : Forces 13 101 14 [1,6,0,0,8,4,11,10,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279381 : Forces 13 101 13 [1,6,0,0,8,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363282⟩, step363283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191431 : Forces 13 101 12 [1,6,0,0,8,4,11,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279381
  decide +kernel

theorem step411253 : Forces 13 101 15 [1,6,0,0,8,4,0,10,9,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step411254 : Forces 13 101 15 [1,6,14,0,8,4,0,10,9,11,2,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step411255 : Forces 13 101 15 [1,6,0,14,8,4,0,10,9,11,2,3] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step411256 : Forces 13 101 15 [1,6,0,0,8,4,14,10,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step363285 : Forces 13 101 14 [1,6,0,0,8,4,0,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step411253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411254⟩, step411255⟩, True.intro⟩, True.intro⟩, step411256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279382 : Forces 13 101 13 [1,6,0,0,8,4,0,10,9,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363285
  decide +kernel

theorem step191432 : Forces 13 101 12 [1,6,0,0,8,4,0,10,9,11,2,3] [] Required := by
  refine advance 4 6 ?_ step279382
  decide +kernel

theorem step120236 : Forces 13 101 11 [1,6,0,0,8,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step191428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191429⟩, step191430⟩, True.intro⟩, True.intro⟩, step191431⟩, True.intro⟩, True.intro⟩, step191432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120237 : Forces 13 101 11 [1,6,0,0,8,4,0,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65354 : Forces 13 101 10 [1,6,0,0,8,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120233⟩, step120234⟩, True.intro⟩, True.intro⟩, step120235⟩, step120236⟩, True.intro⟩, step120237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65355 : Forces 13 101 10 [1,6,0,0,8,4,0,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x4d11ce71618c6),(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step30870 : Forces 13 101 9 [1,6,0,0,8,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65350⟩, step65351⟩, True.intro⟩, True.intro⟩, step65352⟩, step65353⟩, step65354⟩, step65355⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
