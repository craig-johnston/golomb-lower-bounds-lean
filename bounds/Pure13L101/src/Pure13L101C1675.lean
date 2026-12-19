import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152062 : Forces 13 101 11 [1,6,9,0,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step232416 : Forces 13 101 12 [1,6,9,10,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step232417 : Forces 13 101 12 [1,6,9,10,8,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step232418 : Forces 13 101 12 [1,6,9,10,8,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232419 : Forces 13 101 12 [1,6,9,10,8,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232420 : Forces 13 101 12 [1,6,9,10,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152063 : Forces 13 101 11 [1,6,9,10,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232417⟩, step232418⟩, True.intro⟩, step232419⟩, step232420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232421 : Forces 13 101 12 [1,6,9,0,8,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step327175 : Forces 13 101 13 [1,6,9,11,8,10,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327176 : Forces 13 101 13 [1,6,9,11,8,10,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327177 : Forces 13 101 13 [1,6,9,11,8,10,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327178 : Forces 13 101 13 [1,6,9,11,8,10,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232422 : Forces 13 101 12 [1,6,9,11,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327176⟩, True.intro⟩, step327177⟩, step327178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232423 : Forces 13 101 12 [1,6,9,0,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232424 : Forces 13 101 12 [1,6,9,0,8,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232425 : Forces 13 101 12 [1,6,9,0,8,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152064 : Forces 13 101 11 [1,6,9,0,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232422⟩, True.intro⟩, True.intro⟩, step232423⟩, True.intro⟩, step232424⟩, step232425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232426 : Forces 13 101 12 [1,6,9,0,8,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step327179 : Forces 13 101 13 [1,6,9,11,8,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327180 : Forces 13 101 13 [1,6,9,11,8,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step327181 : Forces 13 101 13 [1,6,9,11,8,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327182 : Forces 13 101 13 [1,6,9,11,8,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232427 : Forces 13 101 12 [1,6,9,11,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327180⟩, True.intro⟩, True.intro⟩, step327181⟩, step327182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327183 : Forces 13 101 13 [1,6,9,0,8,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step327184 : Forces 13 101 13 [1,6,9,12,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step327185 : Forces 13 101 13 [1,6,9,0,8,11,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327186 : Forces 13 101 13 [1,6,9,0,8,11,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232428 : Forces 13 101 12 [1,6,9,0,8,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327185⟩, step327186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232429 : Forces 13 101 12 [1,6,9,0,8,0,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232430 : Forces 13 101 12 [1,6,9,0,8,0,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152065 : Forces 13 101 11 [1,6,9,0,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232427⟩, True.intro⟩, step232428⟩, True.intro⟩, True.intro⟩, step232429⟩, step232430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232431 : Forces 13 101 12 [1,6,9,0,8,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step327187 : Forces 13 101 13 [1,6,9,11,8,0,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step327188 : Forces 13 101 13 [1,6,9,11,8,12,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step327189 : Forces 13 101 13 [1,6,9,11,8,0,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step327190 : Forces 13 101 13 [1,6,9,11,8,0,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232432 : Forces 13 101 12 [1,6,9,11,8,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327188⟩, step327189⟩, True.intro⟩, True.intro⟩, step327190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327191 : Forces 13 101 13 [1,6,9,0,8,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step393188 : Forces 13 101 14 [1,6,9,12,8,11,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393189 : Forces 13 101 14 [1,6,9,12,8,11,13,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step393190 : Forces 13 101 14 [1,6,9,12,8,11,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327192 : Forces 13 101 13 [1,6,9,12,8,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393189⟩, True.intro⟩, True.intro⟩, step393190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327193 : Forces 13 101 13 [1,6,9,0,8,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327194 : Forces 13 101 13 [1,6,9,0,8,11,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232433 : Forces 13 101 12 [1,6,9,0,8,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327192⟩, True.intro⟩, True.intro⟩, step327193⟩, True.intro⟩, True.intro⟩, step327194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232434 : Forces 13 101 12 [1,6,9,0,8,0,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232435 : Forces 13 101 12 [1,6,9,0,8,0,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152066 : Forces 13 101 11 [1,6,9,0,8,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232432⟩, True.intro⟩, step232433⟩, step232434⟩, True.intro⟩, True.intro⟩, step232435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152067 : Forces 13 101 11 [1,6,9,0,8,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89400 : Forces 13 101 10 [1,6,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152063⟩, True.intro⟩, step152064⟩, step152065⟩, True.intro⟩, step152066⟩, step152067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152068 : Forces 13 101 11 [1,6,0,9,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step152069 : Forces 13 101 11 [1,6,10,9,8,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step232436 : Forces 13 101 12 [1,6,0,9,8,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232437 : Forces 13 101 12 [1,6,11,9,8,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step327195 : Forces 13 101 13 [1,6,0,9,8,10,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327196 : Forces 13 101 13 [1,6,12,9,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step327197 : Forces 13 101 13 [1,6,0,9,8,10,11,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327198 : Forces 13 101 13 [1,6,0,9,8,10,11,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232438 : Forces 13 101 12 [1,6,0,9,8,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327197⟩, step327198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327199 : Forces 13 101 13 [1,6,0,9,8,10,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327200 : Forces 13 101 13 [1,6,12,9,8,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step327201 : Forces 13 101 13 [1,6,0,9,8,10,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327202 : Forces 13 101 13 [1,6,0,9,8,10,0,4,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232439 : Forces 13 101 12 [1,6,0,9,8,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327201⟩, True.intro⟩, True.intro⟩, step327202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327203 : Forces 13 101 13 [1,6,0,9,8,10,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327204 : Forces 13 101 13 [1,6,12,9,8,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step327205 : Forces 13 101 13 [1,6,0,9,8,10,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327206 : Forces 13 101 13 [1,6,0,9,8,10,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232440 : Forces 13 101 12 [1,6,0,9,8,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327205⟩, True.intro⟩, step327206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152070 : Forces 13 101 11 [1,6,0,9,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232438⟩, True.intro⟩, step232439⟩, step232440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232441 : Forces 13 101 12 [1,6,0,9,8,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step232442 : Forces 13 101 12 [1,6,11,9,8,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327207 : Forces 13 101 13 [1,6,0,9,8,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327208 : Forces 13 101 13 [1,6,12,9,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step393191 : Forces 13 101 14 [1,6,0,9,8,11,10,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393192 : Forces 13 101 14 [1,6,13,9,8,11,10,4,12,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393193 : Forces 13 101 14 [1,6,0,9,8,11,10,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step327209 : Forces 13 101 13 [1,6,0,9,8,11,10,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327210 : Forces 13 101 13 [1,6,0,9,8,11,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232443 : Forces 13 101 12 [1,6,0,9,8,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327209⟩, step327210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327211 : Forces 13 101 13 [1,6,0,9,8,0,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393194 : Forces 13 101 14 [1,6,12,9,8,0,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393195 : Forces 13 101 14 [1,6,12,9,8,13,10,4,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step393196 : Forces 13 101 14 [1,6,12,9,8,0,10,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327212 : Forces 13 101 13 [1,6,12,9,8,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393197 : Forces 13 101 14 [1,6,0,9,8,12,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393198 : Forces 13 101 14 [1,6,13,9,8,12,10,4,11,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393199 : Forces 13 101 14 [1,6,0,9,8,12,10,4,11,13,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step327213 : Forces 13 101 13 [1,6,0,9,8,12,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327214 : Forces 13 101 13 [1,6,0,9,8,0,10,4,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232444 : Forces 13 101 12 [1,6,0,9,8,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327212⟩, True.intro⟩, True.intro⟩, step327213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232445 : Forces 13 101 12 [1,6,0,9,8,0,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152071 : Forces 13 101 11 [1,6,0,9,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232442⟩, True.intro⟩, True.intro⟩, step232443⟩, True.intro⟩, True.intro⟩, step232444⟩, step232445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232446 : Forces 13 101 12 [1,6,0,9,8,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step232447 : Forces 13 101 12 [1,6,11,9,8,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327215 : Forces 13 101 13 [1,6,0,9,8,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327216 : Forces 13 101 13 [1,6,12,9,8,11,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step393200 : Forces 13 101 14 [1,6,0,9,8,11,12,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393201 : Forces 13 101 14 [1,6,13,9,8,11,12,4,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393202 : Forces 13 101 14 [1,6,0,9,8,11,12,4,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step327217 : Forces 13 101 13 [1,6,0,9,8,11,12,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327218 : Forces 13 101 13 [1,6,0,9,8,11,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232448 : Forces 13 101 12 [1,6,0,9,8,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327217⟩, True.intro⟩, True.intro⟩, step327218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327219 : Forces 13 101 13 [1,6,0,9,8,0,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393203 : Forces 13 101 14 [1,6,12,9,8,0,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393204 : Forces 13 101 14 [1,6,12,9,8,13,11,4,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step393205 : Forces 13 101 14 [1,6,12,9,8,0,11,4,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327220 : Forces 13 101 13 [1,6,12,9,8,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393206 : Forces 13 101 14 [1,6,0,9,8,12,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393207 : Forces 13 101 14 [1,6,13,9,8,12,11,4,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step393208 : Forces 13 101 14 [1,6,0,9,8,12,11,4,10,13,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step327221 : Forces 13 101 13 [1,6,0,9,8,12,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327222 : Forces 13 101 13 [1,6,0,9,8,0,11,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232449 : Forces 13 101 12 [1,6,0,9,8,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327220⟩, True.intro⟩, True.intro⟩, step327221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232450 : Forces 13 101 12 [1,6,0,9,8,0,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152072 : Forces 13 101 11 [1,6,0,9,8,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232447⟩, True.intro⟩, True.intro⟩, step232448⟩, step232449⟩, True.intro⟩, True.intro⟩, step232450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232451 : Forces 13 101 12 [1,6,0,9,8,0,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step232452 : Forces 13 101 12 [1,6,11,9,8,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327223 : Forces 13 101 13 [1,6,0,9,8,11,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327224 : Forces 13 101 13 [1,6,12,9,8,11,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step427602 : Forces 13 101 15 [1,6,0,9,8,11,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427603 : Forces 13 101 15 [1,6,14,9,8,11,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step427604 : Forces 13 101 15 [1,6,0,9,8,11,12,4,14,10,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step393209 : Forces 13 101 14 [1,6,0,9,8,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327225 : Forces 13 101 13 [1,6,0,9,8,11,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393209
  decide +kernel

theorem step427605 : Forces 13 101 15 [1,6,0,9,8,11,0,4,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step427606 : Forces 13 101 15 [1,6,14,9,8,11,0,4,12,10,3,2] [] Required := by
  refine collision 2 5 7 12 31 ?_
  decide +kernel

theorem step427607 : Forces 13 101 15 [1,6,0,9,8,11,14,4,12,10,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step393210 : Forces 13 101 14 [1,6,0,9,8,11,0,4,12,10,3,2] [] Required := by
  refine splitGap ?_ step427605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327226 : Forces 13 101 13 [1,6,0,9,8,11,0,4,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393210
  decide +kernel

theorem step232453 : Forces 13 101 12 [1,6,0,9,8,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327225⟩, True.intro⟩, step327226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232454 : Forces 13 101 12 [1,6,0,9,8,0,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232455 : Forces 13 101 12 [1,6,0,9,8,0,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152073 : Forces 13 101 11 [1,6,0,9,8,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232452⟩, True.intro⟩, True.intro⟩, step232453⟩, step232454⟩, True.intro⟩, step232455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89401 : Forces 13 101 10 [1,6,0,9,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152069⟩, True.intro⟩, True.intro⟩, step152070⟩, step152071⟩, True.intro⟩, step152072⟩, step152073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152074 : Forces 13 101 11 [1,6,0,0,8,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step152075 : Forces 13 101 11 [1,6,10,0,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step232456 : Forces 13 101 12 [1,6,0,10,8,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232457 : Forces 13 101 12 [1,6,11,10,8,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step327227 : Forces 13 101 13 [1,6,0,10,8,9,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327228 : Forces 13 101 13 [1,6,12,10,8,9,11,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step327229 : Forces 13 101 13 [1,6,0,10,8,9,11,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327230 : Forces 13 101 13 [1,6,0,10,8,9,11,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232458 : Forces 13 101 12 [1,6,0,10,8,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327229⟩, step327230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327231 : Forces 13 101 13 [1,6,0,10,8,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327232 : Forces 13 101 13 [1,6,12,10,8,9,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327233 : Forces 13 101 13 [1,6,0,10,8,9,12,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step327234 : Forces 13 101 13 [1,6,0,10,8,9,0,4,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232459 : Forces 13 101 12 [1,6,0,10,8,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327233⟩, True.intro⟩, True.intro⟩, step327234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327235 : Forces 13 101 13 [1,6,0,10,8,9,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327236 : Forces 13 101 13 [1,6,12,10,8,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327237 : Forces 13 101 13 [1,6,0,10,8,9,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327238 : Forces 13 101 13 [1,6,0,10,8,9,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232460 : Forces 13 101 12 [1,6,0,10,8,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327237⟩, True.intro⟩, step327238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152076 : Forces 13 101 11 [1,6,0,10,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232458⟩, True.intro⟩, step232459⟩, step232460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232461 : Forces 13 101 12 [1,6,0,0,8,9,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step232462 : Forces 13 101 12 [1,6,11,0,8,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step232463 : Forces 13 101 12 [1,6,0,11,8,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327239 : Forces 13 101 13 [1,6,0,0,8,9,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327240 : Forces 13 101 13 [1,6,12,0,8,9,10,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step393211 : Forces 13 101 14 [1,6,0,12,8,9,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393212 : Forces 13 101 14 [1,6,13,12,8,9,10,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step393213 : Forces 13 101 14 [1,6,0,12,8,9,10,4,11,13,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step327241 : Forces 13 101 13 [1,6,0,12,8,9,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327242 : Forces 13 101 13 [1,6,0,0,8,9,10,4,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232464 : Forces 13 101 12 [1,6,0,0,8,9,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327240⟩, step327241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232465 : Forces 13 101 12 [1,6,0,0,8,9,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152077 : Forces 13 101 11 [1,6,0,0,8,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232462⟩, step232463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232464⟩, step232465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232466 : Forces 13 101 12 [1,6,0,0,8,9,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step232467 : Forces 13 101 12 [1,6,11,0,8,9,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step327243 : Forces 13 101 13 [1,6,0,11,8,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327244 : Forces 13 101 13 [1,6,12,11,8,9,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step393214 : Forces 13 101 14 [1,6,0,11,8,9,12,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393215 : Forces 13 101 14 [1,6,13,11,8,9,12,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step393216 : Forces 13 101 14 [1,6,0,11,8,9,12,4,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step327245 : Forces 13 101 13 [1,6,0,11,8,9,12,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327246 : Forces 13 101 13 [1,6,0,11,8,9,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232468 : Forces 13 101 12 [1,6,0,11,8,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327245⟩, True.intro⟩, True.intro⟩, step327246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327247 : Forces 13 101 13 [1,6,0,0,8,9,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393217 : Forces 13 101 14 [1,6,12,0,8,9,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step393218 : Forces 13 101 14 [1,6,12,13,8,9,11,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step393219 : Forces 13 101 14 [1,6,12,0,8,9,11,4,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327248 : Forces 13 101 13 [1,6,12,0,8,9,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327249 : Forces 13 101 13 [1,6,0,12,8,9,11,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327250 : Forces 13 101 13 [1,6,0,0,8,9,11,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232469 : Forces 13 101 12 [1,6,0,0,8,9,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327248⟩, step327249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232470 : Forces 13 101 12 [1,6,0,0,8,9,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152078 : Forces 13 101 11 [1,6,0,0,8,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232467⟩, step232468⟩, True.intro⟩, True.intro⟩, step232469⟩, True.intro⟩, True.intro⟩, step232470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232471 : Forces 13 101 12 [1,6,0,0,8,9,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step232472 : Forces 13 101 12 [1,6,11,0,8,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step327251 : Forces 13 101 13 [1,6,0,11,8,9,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327252 : Forces 13 101 13 [1,6,12,11,8,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step427608 : Forces 13 101 15 [1,6,0,11,8,9,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427609 : Forces 13 101 15 [1,6,14,11,8,9,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step427610 : Forces 13 101 15 [1,6,0,11,8,9,12,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step393220 : Forces 13 101 14 [1,6,0,11,8,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327253 : Forces 13 101 13 [1,6,0,11,8,9,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393220
  decide +kernel

theorem step427611 : Forces 13 101 15 [1,6,0,11,8,9,0,4,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step427612 : Forces 13 101 15 [1,6,14,11,8,9,0,4,12,10,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step427613 : Forces 13 101 15 [1,6,0,11,8,9,14,4,12,10,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step393221 : Forces 13 101 14 [1,6,0,11,8,9,0,4,12,10,3,2] [] Required := by
  refine splitGap ?_ step427611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327254 : Forces 13 101 13 [1,6,0,11,8,9,0,4,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393221
  decide +kernel

theorem step232473 : Forces 13 101 12 [1,6,0,11,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327253⟩, True.intro⟩, step327254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232474 : Forces 13 101 12 [1,6,0,0,8,9,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232475 : Forces 13 101 12 [1,6,0,0,8,9,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152079 : Forces 13 101 11 [1,6,0,0,8,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232472⟩, step232473⟩, True.intro⟩, True.intro⟩, step232474⟩, True.intro⟩, step232475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89402 : Forces 13 101 10 [1,6,0,0,8,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152075⟩, step152076⟩, True.intro⟩, True.intro⟩, step152077⟩, True.intro⟩, step152078⟩, step152079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152080 : Forces 13 101 11 [1,6,0,0,8,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step232476 : Forces 13 101 12 [1,6,10,0,8,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step327255 : Forces 13 101 13 [1,6,10,11,8,0,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327256 : Forces 13 101 13 [1,6,10,11,8,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step327257 : Forces 13 101 13 [1,6,10,11,8,0,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step327258 : Forces 13 101 13 [1,6,10,11,8,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232477 : Forces 13 101 12 [1,6,10,11,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327256⟩, True.intro⟩, True.intro⟩, step327257⟩, step327258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327259 : Forces 13 101 13 [1,6,10,0,8,11,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step327260 : Forces 13 101 13 [1,6,10,12,8,11,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327261 : Forces 13 101 13 [1,6,10,0,8,11,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step327262 : Forces 13 101 13 [1,6,10,0,8,11,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232478 : Forces 13 101 12 [1,6,10,0,8,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327261⟩, step327262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327263 : Forces 13 101 13 [1,6,10,0,8,0,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427614 : Forces 13 101 15 [1,6,10,12,8,0,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427615 : Forces 13 101 15 [1,6,10,12,8,14,9,4,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step427616 : Forces 13 101 15 [1,6,10,12,8,0,9,4,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393222 : Forces 13 101 14 [1,6,10,12,8,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327264 : Forces 13 101 13 [1,6,10,12,8,0,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393222
  decide +kernel

theorem step427617 : Forces 13 101 15 [1,6,10,0,8,12,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427618 : Forces 13 101 15 [1,6,10,14,8,12,9,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427619 : Forces 13 101 15 [1,6,10,0,8,12,9,4,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393223 : Forces 13 101 14 [1,6,10,0,8,12,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327265 : Forces 13 101 13 [1,6,10,0,8,12,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393223
  decide +kernel

theorem step327266 : Forces 13 101 13 [1,6,10,0,8,0,9,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232479 : Forces 13 101 12 [1,6,10,0,8,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327264⟩, True.intro⟩, step327265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232480 : Forces 13 101 12 [1,6,10,0,8,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152081 : Forces 13 101 11 [1,6,10,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232477⟩, True.intro⟩, step232478⟩, True.intro⟩, True.intro⟩, step232479⟩, step232480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232481 : Forces 13 101 12 [1,6,0,10,8,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step232482 : Forces 13 101 12 [1,6,11,10,8,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step327267 : Forces 13 101 13 [1,6,0,10,8,11,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327268 : Forces 13 101 13 [1,6,12,10,8,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step427620 : Forces 13 101 15 [1,6,0,10,8,11,9,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427621 : Forces 13 101 15 [1,6,14,10,8,11,9,4,12,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427622 : Forces 13 101 15 [1,6,0,10,8,11,9,4,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393224 : Forces 13 101 14 [1,6,0,10,8,11,9,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step427620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327269 : Forces 13 101 13 [1,6,0,10,8,11,9,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393224
  decide +kernel

theorem step427623 : Forces 13 101 15 [1,6,0,10,8,11,9,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427624 : Forces 13 101 15 [1,6,14,10,8,11,9,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427625 : Forces 13 101 15 [1,6,0,10,8,11,9,4,14,12,3,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step393225 : Forces 13 101 14 [1,6,0,10,8,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step427623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327270 : Forces 13 101 13 [1,6,0,10,8,11,9,4,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step393225
  decide +kernel

theorem step232483 : Forces 13 101 12 [1,6,0,10,8,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327269⟩, step327270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327271 : Forces 13 101 13 [1,6,0,10,8,0,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327272 : Forces 13 101 13 [1,6,12,10,8,0,9,4,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step427626 : Forces 13 101 15 [1,6,0,10,8,12,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427627 : Forces 13 101 15 [1,6,14,10,8,12,9,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427628 : Forces 13 101 15 [1,6,0,10,8,12,9,4,11,14,3,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step393226 : Forces 13 101 14 [1,6,0,10,8,12,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327273 : Forces 13 101 13 [1,6,0,10,8,12,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393226
  decide +kernel

theorem step327274 : Forces 13 101 13 [1,6,0,10,8,0,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232484 : Forces 13 101 12 [1,6,0,10,8,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327272⟩, True.intro⟩, True.intro⟩, step327273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327275 : Forces 13 101 13 [1,6,0,10,8,0,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step327276 : Forces 13 101 13 [1,6,12,10,8,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step442735 : Forces 13 101 16 [1,6,0,10,8,12,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442736 : Forces 13 101 16 [1,6,15,10,8,12,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442737 : Forces 13 101 16 [1,6,0,10,8,12,9,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step427629 : Forces 13 101 15 [1,6,0,10,8,12,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393227 : Forces 13 101 14 [1,6,0,10,8,12,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427629
  decide +kernel

theorem step327277 : Forces 13 101 13 [1,6,0,10,8,12,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393227
  decide +kernel

theorem step327278 : Forces 13 101 13 [1,6,0,10,8,0,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232485 : Forces 13 101 12 [1,6,0,10,8,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327276⟩, True.intro⟩, True.intro⟩, step327277⟩, True.intro⟩, True.intro⟩, step327278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152082 : Forces 13 101 11 [1,6,0,10,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232482⟩, True.intro⟩, True.intro⟩, step232483⟩, True.intro⟩, True.intro⟩, step232484⟩, step232485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232486 : Forces 13 101 12 [1,6,0,0,8,10,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step232487 : Forces 13 101 12 [1,6,11,0,8,10,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step232488 : Forces 13 101 12 [1,6,0,11,8,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327279 : Forces 13 101 13 [1,6,0,0,8,10,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327280 : Forces 13 101 13 [1,6,12,0,8,10,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step427630 : Forces 13 101 15 [1,6,0,12,8,10,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427631 : Forces 13 101 15 [1,6,14,12,8,10,9,4,11,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step427632 : Forces 13 101 15 [1,6,0,12,8,10,9,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393228 : Forces 13 101 14 [1,6,0,12,8,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327281 : Forces 13 101 13 [1,6,0,12,8,10,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393228
  decide +kernel

theorem step327282 : Forces 13 101 13 [1,6,0,0,8,10,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232489 : Forces 13 101 12 [1,6,0,0,8,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327280⟩, step327281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327283 : Forces 13 101 13 [1,6,0,0,8,10,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step327284 : Forces 13 101 13 [1,6,12,0,8,10,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step442738 : Forces 13 101 16 [1,6,0,12,8,10,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442739 : Forces 13 101 16 [1,6,15,12,8,10,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step442740 : Forces 13 101 16 [1,6,0,12,8,10,9,4,15,11,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step427633 : Forces 13 101 15 [1,6,0,12,8,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393229 : Forces 13 101 14 [1,6,0,12,8,10,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427633
  decide +kernel

theorem step327285 : Forces 13 101 13 [1,6,0,12,8,10,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393229
  decide +kernel

theorem step327286 : Forces 13 101 13 [1,6,0,0,8,10,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232490 : Forces 13 101 12 [1,6,0,0,8,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327284⟩, step327285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152083 : Forces 13 101 11 [1,6,0,0,8,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232487⟩, step232488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232489⟩, step232490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232491 : Forces 13 101 12 [1,6,0,0,8,0,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step327287 : Forces 13 101 13 [1,6,11,0,8,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step327288 : Forces 13 101 13 [1,6,11,12,8,0,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step442741 : Forces 13 101 16 [1,6,11,0,8,12,9,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442742 : Forces 13 101 16 [1,6,11,15,8,12,9,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step442743 : Forces 13 101 16 [1,6,11,0,8,12,9,4,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427634 : Forces 13 101 15 [1,6,11,0,8,12,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393230 : Forces 13 101 14 [1,6,11,0,8,12,9,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427634
  decide +kernel

theorem step327289 : Forces 13 101 13 [1,6,11,0,8,12,9,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393230
  decide +kernel

theorem step327290 : Forces 13 101 13 [1,6,11,0,8,0,9,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232492 : Forces 13 101 12 [1,6,11,0,8,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327288⟩, True.intro⟩, step327289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327291 : Forces 13 101 13 [1,6,0,11,8,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step327292 : Forces 13 101 13 [1,6,12,11,8,0,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step442744 : Forces 13 101 16 [1,6,0,11,8,12,9,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442745 : Forces 13 101 16 [1,6,15,11,8,12,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step442746 : Forces 13 101 16 [1,6,0,11,8,12,9,4,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427635 : Forces 13 101 15 [1,6,0,11,8,12,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393231 : Forces 13 101 14 [1,6,0,11,8,12,9,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427635
  decide +kernel

theorem step327293 : Forces 13 101 13 [1,6,0,11,8,12,9,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393231
  decide +kernel

theorem step327294 : Forces 13 101 13 [1,6,0,11,8,0,9,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step232493 : Forces 13 101 12 [1,6,0,11,8,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327292⟩, True.intro⟩, True.intro⟩, step327293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327295 : Forces 13 101 13 [1,6,0,0,8,11,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step327296 : Forces 13 101 13 [1,6,12,0,8,11,9,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327297 : Forces 13 101 13 [1,6,0,12,8,11,9,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step327298 : Forces 13 101 13 [1,6,0,0,8,11,9,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step232494 : Forces 13 101 12 [1,6,0,0,8,11,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327296⟩, step327297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232495 : Forces 13 101 12 [1,6,0,0,8,0,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152084 : Forces 13 101 11 [1,6,0,0,8,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232492⟩, step232493⟩, True.intro⟩, step232494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152085 : Forces 13 101 11 [1,6,0,0,8,0,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89403 : Forces 13 101 10 [1,6,0,0,8,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152081⟩, step152082⟩, True.intro⟩, step152083⟩, True.intro⟩, True.intro⟩, step152084⟩, step152085⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
