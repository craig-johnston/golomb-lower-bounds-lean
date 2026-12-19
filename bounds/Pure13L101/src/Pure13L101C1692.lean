import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43146 : Forces 13 101 9 [1,0,0,0,6,7,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step152601 : Forces 13 101 11 [1,8,0,0,6,7,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step233274 : Forces 13 101 12 [1,8,10,0,6,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233275 : Forces 13 101 12 [1,8,10,11,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step233276 : Forces 13 101 12 [1,8,10,0,6,7,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328213 : Forces 13 101 13 [1,8,10,0,6,7,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328214 : Forces 13 101 13 [1,8,10,12,6,7,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step328215 : Forces 13 101 13 [1,8,10,0,6,7,12,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step328216 : Forces 13 101 13 [1,8,10,0,6,7,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233277 : Forces 13 101 12 [1,8,10,0,6,7,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328214⟩, True.intro⟩, True.intro⟩, step328215⟩, True.intro⟩, True.intro⟩, step328216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328217 : Forces 13 101 13 [1,8,10,0,6,7,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step328218 : Forces 13 101 13 [1,8,10,12,6,7,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step328219 : Forces 13 101 13 [1,8,10,0,6,7,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328220 : Forces 13 101 13 [1,8,10,0,6,7,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233278 : Forces 13 101 12 [1,8,10,0,6,7,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328218⟩, True.intro⟩, True.intro⟩, step328219⟩, True.intro⟩, step328220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152602 : Forces 13 101 11 [1,8,10,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233275⟩, True.intro⟩, True.intro⟩, step233276⟩, True.intro⟩, step233277⟩, step233278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233279 : Forces 13 101 12 [1,8,0,10,6,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233280 : Forces 13 101 12 [1,8,11,10,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step328221 : Forces 13 101 13 [1,8,0,10,6,7,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328222 : Forces 13 101 13 [1,8,12,10,6,7,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step328223 : Forces 13 101 13 [1,8,0,10,6,7,11,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step328224 : Forces 13 101 13 [1,8,0,10,6,7,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233281 : Forces 13 101 12 [1,8,0,10,6,7,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328223⟩, step328224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328225 : Forces 13 101 13 [1,8,0,10,6,7,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328226 : Forces 13 101 13 [1,8,12,10,6,7,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328227 : Forces 13 101 13 [1,8,0,10,6,7,12,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step328228 : Forces 13 101 13 [1,8,0,10,6,7,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233282 : Forces 13 101 12 [1,8,0,10,6,7,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328227⟩, True.intro⟩, True.intro⟩, step328228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233283 : Forces 13 101 12 [1,8,0,10,6,7,0,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152603 : Forces 13 101 11 [1,8,0,10,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233281⟩, True.intro⟩, step233282⟩, step233283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233284 : Forces 13 101 12 [1,8,0,0,6,7,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step328229 : Forces 13 101 13 [1,8,11,0,6,7,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step328230 : Forces 13 101 13 [1,8,11,12,6,7,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step442912 : Forces 13 101 16 [1,8,11,0,6,7,10,4,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442913 : Forces 13 101 16 [1,8,11,15,6,7,10,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step442914 : Forces 13 101 16 [1,8,11,0,6,7,10,4,12,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step428107 : Forces 13 101 15 [1,8,11,0,6,7,10,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step442912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393942 : Forces 13 101 14 [1,8,11,0,6,7,10,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step428107
  decide +kernel

theorem step328231 : Forces 13 101 13 [1,8,11,0,6,7,10,4,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step393942
  decide +kernel

theorem step328232 : Forces 13 101 13 [1,8,11,0,6,7,10,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233285 : Forces 13 101 12 [1,8,11,0,6,7,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328231⟩, step328232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233286 : Forces 13 101 12 [1,8,0,11,6,7,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step328233 : Forces 13 101 13 [1,8,0,0,6,7,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328234 : Forces 13 101 13 [1,8,12,0,6,7,10,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step328235 : Forces 13 101 13 [1,8,0,12,6,7,10,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328236 : Forces 13 101 13 [1,8,0,0,6,7,10,4,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233287 : Forces 13 101 12 [1,8,0,0,6,7,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328234⟩, step328235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233288 : Forces 13 101 12 [1,8,0,0,6,7,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152604 : Forces 13 101 11 [1,8,0,0,6,7,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233285⟩, step233286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233287⟩, step233288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233289 : Forces 13 101 12 [1,8,0,0,6,7,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328237 : Forces 13 101 13 [1,8,11,0,6,7,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328238 : Forces 13 101 13 [1,8,11,12,6,7,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328239 : Forces 13 101 13 [1,8,11,0,6,7,12,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step328240 : Forces 13 101 13 [1,8,11,0,6,7,0,4,10,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step233290 : Forces 13 101 12 [1,8,11,0,6,7,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328238⟩, True.intro⟩, True.intro⟩, step328239⟩, True.intro⟩, True.intro⟩, step328240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328241 : Forces 13 101 13 [1,8,0,11,6,7,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328242 : Forces 13 101 13 [1,8,12,11,6,7,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328243 : Forces 13 101 13 [1,8,0,11,6,7,12,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step328244 : Forces 13 101 13 [1,8,0,11,6,7,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233291 : Forces 13 101 12 [1,8,0,11,6,7,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328243⟩, True.intro⟩, True.intro⟩, step328244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328245 : Forces 13 101 13 [1,8,0,0,6,7,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step448824 : Forces 13 101 17 [1,8,12,0,6,7,11,4,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448825 : Forces 13 101 17 [1,8,12,16,6,7,11,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step448826 : Forces 13 101 17 [1,8,12,0,6,7,11,4,10,16,3,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step442915 : Forces 13 101 16 [1,8,12,0,6,7,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step448824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428108 : Forces 13 101 15 [1,8,12,0,6,7,11,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442915
  decide +kernel

theorem step393943 : Forces 13 101 14 [1,8,12,0,6,7,11,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428108
  decide +kernel

theorem step328246 : Forces 13 101 13 [1,8,12,0,6,7,11,4,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step393943
  decide +kernel

theorem step328247 : Forces 13 101 13 [1,8,0,12,6,7,11,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328248 : Forces 13 101 13 [1,8,0,0,6,7,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233292 : Forces 13 101 12 [1,8,0,0,6,7,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328246⟩, step328247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233293 : Forces 13 101 12 [1,8,0,0,6,7,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152605 : Forces 13 101 11 [1,8,0,0,6,7,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233290⟩, step233291⟩, True.intro⟩, True.intro⟩, step233292⟩, True.intro⟩, True.intro⟩, step233293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152606 : Forces 13 101 11 [1,8,0,0,6,7,0,4,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step89712 : Forces 13 101 10 [1,8,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152602⟩, step152603⟩, True.intro⟩, True.intro⟩, step152604⟩, True.intro⟩, step152605⟩, step152606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43147 : Forces 13 101 9 [1,8,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89712
  decide +kernel

theorem step89713 : Forces 13 101 10 [1,0,8,0,6,7,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step233294 : Forces 13 101 12 [1,9,8,0,6,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233295 : Forces 13 101 12 [1,9,8,11,6,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step233296 : Forces 13 101 12 [1,9,8,0,6,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step328249 : Forces 13 101 13 [1,9,8,0,6,7,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328250 : Forces 13 101 13 [1,9,8,12,6,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step428109 : Forces 13 101 15 [1,9,8,0,6,7,12,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428110 : Forces 13 101 15 [1,9,8,14,6,7,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428111 : Forces 13 101 15 [1,9,8,0,6,7,12,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393944 : Forces 13 101 14 [1,9,8,0,6,7,12,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328251 : Forces 13 101 13 [1,9,8,0,6,7,12,4,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step393944
  decide +kernel

theorem step328252 : Forces 13 101 13 [1,9,8,0,6,7,0,4,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233297 : Forces 13 101 12 [1,9,8,0,6,7,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328250⟩, True.intro⟩, True.intro⟩, step328251⟩, True.intro⟩, True.intro⟩, step328252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328253 : Forces 13 101 13 [1,9,8,0,6,7,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step328254 : Forces 13 101 13 [1,9,8,12,6,7,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step328255 : Forces 13 101 13 [1,9,8,0,6,7,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328256 : Forces 13 101 13 [1,9,8,0,6,7,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233298 : Forces 13 101 12 [1,9,8,0,6,7,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328254⟩, True.intro⟩, True.intro⟩, step328255⟩, True.intro⟩, step328256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152607 : Forces 13 101 11 [1,9,8,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233295⟩, True.intro⟩, True.intro⟩, step233296⟩, True.intro⟩, step233297⟩, step233298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89714 : Forces 13 101 10 [1,9,8,0,6,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152607
  decide +kernel

theorem step89715 : Forces 13 101 10 [1,0,8,9,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca1ce4162882),(834,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89716 : Forces 13 101 10 [1,0,8,0,6,7,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step89717 : Forces 13 101 10 [1,0,8,0,6,7,0,4,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step152608 : Forces 13 101 11 [1,0,8,0,6,7,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step442916 : Forces 13 101 16 [1,10,8,0,6,7,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step448827 : Forces 13 101 17 [1,10,8,15,6,7,0,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448828 : Forces 13 101 17 [1,10,8,15,6,7,16,4,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step448829 : Forces 13 101 17 [1,10,8,15,6,7,0,4,16,9,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step442917 : Forces 13 101 16 [1,10,8,15,6,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448828⟩, True.intro⟩, step448829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442918 : Forces 13 101 16 [1,10,8,0,6,7,15,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step442919 : Forces 13 101 16 [1,10,8,0,6,7,0,4,15,9,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step428112 : Forces 13 101 15 [1,10,8,0,6,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442917⟩, True.intro⟩, True.intro⟩, step442918⟩, True.intro⟩, step442919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393945 : Forces 13 101 14 [1,10,8,0,6,7,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428112
  decide +kernel

theorem step328257 : Forces 13 101 13 [1,10,8,0,6,7,0,4,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step393945
  decide +kernel

theorem step233299 : Forces 13 101 12 [1,10,8,0,6,7,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328257
  decide +kernel

theorem step152609 : Forces 13 101 11 [1,10,8,0,6,7,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step233299
  decide +kernel

theorem step152610 : Forces 13 101 11 [1,0,8,10,6,7,0,4,0,9,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152611 : Forces 13 101 11 [1,0,8,0,6,7,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152612 : Forces 13 101 11 [1,0,8,0,6,7,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89718 : Forces 13 101 10 [1,0,8,0,6,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152609⟩, True.intro⟩, step152610⟩, True.intro⟩, True.intro⟩, step152611⟩, True.intro⟩, step152612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43148 : Forces 13 101 9 [1,0,8,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89714⟩, True.intro⟩, step89715⟩, True.intro⟩, True.intro⟩, step89716⟩, True.intro⟩, step89717⟩, step89718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43149 : Forces 13 101 9 [1,0,0,8,6,7,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step43150 : Forces 13 101 9 [1,0,0,0,6,7,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step89719 : Forces 13 101 10 [1,0,0,0,6,7,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step233300 : Forces 13 101 12 [1,9,0,0,6,7,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step428113 : Forces 13 101 15 [1,9,11,0,6,7,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428114 : Forces 13 101 15 [1,9,11,14,6,7,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428115 : Forces 13 101 15 [1,9,11,0,6,7,14,4,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428116 : Forces 13 101 15 [1,9,11,0,6,7,0,4,8,14,3,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step393946 : Forces 13 101 14 [1,9,11,0,6,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step428113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428114⟩, True.intro⟩, True.intro⟩, step428115⟩, True.intro⟩, True.intro⟩, step428116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328258 : Forces 13 101 13 [1,9,11,0,6,7,0,4,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step393946
  decide +kernel

theorem step233301 : Forces 13 101 12 [1,9,11,0,6,7,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328258
  decide +kernel

theorem step233302 : Forces 13 101 12 [1,9,0,11,6,7,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step233303 : Forces 13 101 12 [1,9,0,0,6,7,11,4,8,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step233304 : Forces 13 101 12 [1,9,0,0,6,7,0,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step152613 : Forces 13 101 11 [1,9,0,0,6,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step233300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233301⟩, step233302⟩, True.intro⟩, True.intro⟩, step233303⟩, True.intro⟩, True.intro⟩, step233304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89720 : Forces 13 101 10 [1,9,0,0,6,7,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152613
  decide +kernel

theorem step89721 : Forces 13 101 10 [1,0,9,0,6,7,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(889,p 0x19314918a41324e612728d1883162882),(222,p 0x19314918a41324e612728d14830e1882)] ?_
  decide +kernel

theorem step89722 : Forces 13 101 10 [1,0,0,9,6,7,0,4,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89723 : Forces 13 101 10 [1,0,0,0,6,7,9,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step89724 : Forces 13 101 10 [1,0,0,0,6,7,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43151 : Forces 13 101 9 [1,0,0,0,6,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89720⟩, step89721⟩, step89722⟩, True.intro⟩, True.intro⟩, step89723⟩, True.intro⟩, True.intro⟩, step89724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43152 : Forces 13 101 9 [1,0,0,0,6,7,0,4,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19322 : Forces 13 101 8 [1,0,0,0,6,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43147⟩, step43148⟩, step43149⟩, True.intro⟩, True.intro⟩, step43150⟩, True.intro⟩, step43151⟩, step43152⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
