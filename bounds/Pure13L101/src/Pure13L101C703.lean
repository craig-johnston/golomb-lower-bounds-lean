import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120628 : Forces 13 101 11 [1,7,0,0,0,4,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step120629 : Forces 13 101 11 [1,7,10,0,0,4,9,6,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step192171 : Forces 13 101 12 [1,7,0,10,0,4,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step192172 : Forces 13 101 12 [1,7,11,10,0,4,9,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step192173 : Forces 13 101 12 [1,7,0,10,11,4,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step280341 : Forces 13 101 13 [1,7,0,10,0,4,9,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280342 : Forces 13 101 13 [1,7,12,10,0,4,9,6,11,0,2,3] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step280343 : Forces 13 101 13 [1,7,0,10,12,4,9,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step280344 : Forces 13 101 13 [1,7,0,10,0,4,9,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192174 : Forces 13 101 12 [1,7,0,10,0,4,9,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280342⟩, True.intro⟩, step280343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192175 : Forces 13 101 12 [1,7,0,10,0,4,9,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120630 : Forces 13 101 11 [1,7,0,10,0,4,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192172⟩, True.intro⟩, step192173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192174⟩, step192175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192176 : Forces 13 101 12 [1,7,0,0,10,4,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192177 : Forces 13 101 12 [1,7,11,0,10,4,9,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step280345 : Forces 13 101 13 [1,7,0,11,10,4,9,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280346 : Forces 13 101 13 [1,7,12,11,10,4,9,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step280347 : Forces 13 101 13 [1,7,0,11,10,4,9,6,12,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step280348 : Forces 13 101 13 [1,7,0,11,10,4,9,6,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192178 : Forces 13 101 12 [1,7,0,11,10,4,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280347⟩, step280348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280349 : Forces 13 101 13 [1,7,0,0,10,4,9,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step280350 : Forces 13 101 13 [1,7,12,0,10,4,9,6,11,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step280351 : Forces 13 101 13 [1,7,0,12,10,4,9,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step280352 : Forces 13 101 13 [1,7,0,0,10,4,9,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192179 : Forces 13 101 12 [1,7,0,0,10,4,9,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280350⟩, step280351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192180 : Forces 13 101 12 [1,7,0,0,10,4,9,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120631 : Forces 13 101 11 [1,7,0,0,10,4,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192177⟩, step192178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192179⟩, step192180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192181 : Forces 13 101 12 [1,7,0,0,0,4,9,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192182 : Forces 13 101 12 [1,7,11,0,0,4,9,6,10,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step280353 : Forces 13 101 13 [1,7,0,11,0,4,9,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280354 : Forces 13 101 13 [1,7,12,11,0,4,9,6,10,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step280355 : Forces 13 101 13 [1,7,0,11,12,4,9,6,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280356 : Forces 13 101 13 [1,7,0,11,0,4,9,6,10,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step192183 : Forces 13 101 12 [1,7,0,11,0,4,9,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step280353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280354⟩, True.intro⟩, step280355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192184 : Forces 13 101 12 [1,7,0,0,11,4,9,6,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step192185 : Forces 13 101 12 [1,7,0,0,0,4,9,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120632 : Forces 13 101 11 [1,7,0,0,0,4,9,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step192181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192182⟩, step192183⟩, step192184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120633 : Forces 13 101 11 [1,7,0,0,0,4,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step65677 : Forces 13 101 10 [1,7,0,0,0,4,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120629⟩, step120630⟩, step120631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120632⟩, step120633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120634 : Forces 13 101 11 [1,7,0,0,0,4,0,6,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step192186 : Forces 13 101 12 [1,7,10,0,0,4,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280357 : Forces 13 101 13 [1,7,10,11,0,4,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step363999 : Forces 13 101 14 [1,7,10,11,12,4,0,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364000 : Forces 13 101 14 [1,7,10,11,12,4,13,6,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step364001 : Forces 13 101 14 [1,7,10,11,12,4,0,6,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step280358 : Forces 13 101 13 [1,7,10,11,12,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step363999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364000⟩, True.intro⟩, True.intro⟩, step364001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280359 : Forces 13 101 13 [1,7,10,11,0,4,12,6,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280360 : Forces 13 101 13 [1,7,10,11,0,4,0,6,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192187 : Forces 13 101 12 [1,7,10,11,0,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step280357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280358⟩, True.intro⟩, step280359⟩, True.intro⟩, True.intro⟩, step280360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192188 : Forces 13 101 12 [1,7,10,0,11,4,0,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step192189 : Forces 13 101 12 [1,7,10,0,0,4,11,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step192190 : Forces 13 101 12 [1,7,10,0,0,4,0,6,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step120635 : Forces 13 101 11 [1,7,10,0,0,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step192186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192187⟩, step192188⟩, True.intro⟩, step192189⟩, True.intro⟩, True.intro⟩, step192190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192191 : Forces 13 101 12 [1,7,0,10,0,4,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280361 : Forces 13 101 13 [1,7,11,10,0,4,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step364002 : Forces 13 101 14 [1,7,11,10,12,4,0,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364003 : Forces 13 101 14 [1,7,11,10,12,4,13,6,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step364004 : Forces 13 101 14 [1,7,11,10,12,4,0,6,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280362 : Forces 13 101 13 [1,7,11,10,12,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step364002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364003⟩, True.intro⟩, True.intro⟩, step364004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280363 : Forces 13 101 13 [1,7,11,10,0,4,12,6,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step280364 : Forces 13 101 13 [1,7,11,10,0,4,0,6,9,12,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step192192 : Forces 13 101 12 [1,7,11,10,0,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step280361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280362⟩, True.intro⟩, step280363⟩, True.intro⟩, True.intro⟩, step280364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192193 : Forces 13 101 12 [1,7,0,10,11,4,0,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step192194 : Forces 13 101 12 [1,7,0,10,0,4,11,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step192195 : Forces 13 101 12 [1,7,0,10,0,4,0,6,9,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step120636 : Forces 13 101 11 [1,7,0,10,0,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step192191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192192⟩, True.intro⟩, step192193⟩, True.intro⟩, step192194⟩, True.intro⟩, True.intro⟩, step192195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192196 : Forces 13 101 12 [1,7,0,0,10,4,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280365 : Forces 13 101 13 [1,7,11,0,10,4,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step364005 : Forces 13 101 14 [1,7,11,12,10,4,0,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364006 : Forces 13 101 14 [1,7,11,12,10,4,13,6,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step364007 : Forces 13 101 14 [1,7,11,12,10,4,0,6,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280366 : Forces 13 101 13 [1,7,11,12,10,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step364005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364006⟩, True.intro⟩, True.intro⟩, step364007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280367 : Forces 13 101 13 [1,7,11,0,10,4,12,6,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step280368 : Forces 13 101 13 [1,7,11,0,10,4,0,6,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192197 : Forces 13 101 12 [1,7,11,0,10,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step280365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280366⟩, True.intro⟩, True.intro⟩, step280367⟩, True.intro⟩, True.intro⟩, step280368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280369 : Forces 13 101 13 [1,7,0,11,10,4,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step364008 : Forces 13 101 14 [1,7,12,11,10,4,0,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step364009 : Forces 13 101 14 [1,7,12,11,10,4,13,6,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step364010 : Forces 13 101 14 [1,7,12,11,10,4,0,6,9,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step280370 : Forces 13 101 13 [1,7,12,11,10,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step364008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364009⟩, True.intro⟩, True.intro⟩, step364010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364011 : Forces 13 101 14 [1,7,0,11,10,4,12,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364012 : Forces 13 101 14 [1,7,13,11,10,4,12,6,9,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step364013 : Forces 13 101 14 [1,7,0,11,10,4,12,6,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280371 : Forces 13 101 13 [1,7,0,11,10,4,12,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step364011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280372 : Forces 13 101 13 [1,7,0,11,10,4,0,6,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192198 : Forces 13 101 12 [1,7,0,11,10,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step280369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280371⟩, True.intro⟩, True.intro⟩, step280372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192199 : Forces 13 101 12 [1,7,0,0,10,4,11,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step192200 : Forces 13 101 12 [1,7,0,0,10,4,0,6,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step120637 : Forces 13 101 11 [1,7,0,0,10,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step192196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192197⟩, step192198⟩, True.intro⟩, True.intro⟩, step192199⟩, True.intro⟩, True.intro⟩, step192200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192201 : Forces 13 101 12 [1,7,0,0,0,4,10,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step280373 : Forces 13 101 13 [1,7,11,0,0,4,10,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step364014 : Forces 13 101 14 [1,7,11,12,0,4,10,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step364015 : Forces 13 101 14 [1,7,11,12,13,4,10,6,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step364016 : Forces 13 101 14 [1,7,11,12,0,4,10,6,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280374 : Forces 13 101 13 [1,7,11,12,0,4,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step364014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280375 : Forces 13 101 13 [1,7,11,0,12,4,10,6,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step280376 : Forces 13 101 13 [1,7,11,0,0,4,10,6,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192202 : Forces 13 101 12 [1,7,11,0,0,4,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step280373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280374⟩, step280375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280377 : Forces 13 101 13 [1,7,0,11,0,4,10,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280378 : Forces 13 101 13 [1,7,12,11,0,4,10,6,9,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step280379 : Forces 13 101 13 [1,7,0,11,12,4,10,6,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step280380 : Forces 13 101 13 [1,7,0,11,0,4,10,6,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192203 : Forces 13 101 12 [1,7,0,11,0,4,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step280377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280378⟩, True.intro⟩, step280379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192204 : Forces 13 101 12 [1,7,0,0,11,4,10,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step192205 : Forces 13 101 12 [1,7,0,0,0,4,10,6,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step120638 : Forces 13 101 11 [1,7,0,0,0,4,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step192201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192202⟩, step192203⟩, step192204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120639 : Forces 13 101 11 [1,7,0,0,0,4,0,6,9,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65678 : Forces 13 101 10 [1,7,0,0,0,4,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step120634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120635⟩, step120636⟩, step120637⟩, True.intro⟩, step120638⟩, True.intro⟩, True.intro⟩, step120639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120640 : Forces 13 101 11 [1,7,0,0,0,4,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step280381 : Forces 13 101 13 [1,7,10,0,0,4,0,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step364017 : Forces 13 101 14 [1,7,10,12,0,4,0,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step364018 : Forces 13 101 14 [1,7,10,12,13,4,0,6,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step364019 : Forces 13 101 14 [1,7,10,12,0,4,13,6,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step364020 : Forces 13 101 14 [1,7,10,12,0,4,0,6,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step280382 : Forces 13 101 13 [1,7,10,12,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step364017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364018⟩, True.intro⟩, step364019⟩, True.intro⟩, step364020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280383 : Forces 13 101 13 [1,7,10,0,12,4,0,6,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step280384 : Forces 13 101 13 [1,7,10,0,0,4,12,6,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280385 : Forces 13 101 13 [1,7,10,0,0,4,0,6,12,9,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step192206 : Forces 13 101 12 [1,7,10,0,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step280381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280382⟩, step280383⟩, True.intro⟩, step280384⟩, True.intro⟩, step280385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120641 : Forces 13 101 11 [1,7,10,0,0,4,0,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192206
  decide +kernel

theorem step280386 : Forces 13 101 13 [1,7,0,10,0,4,0,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step364021 : Forces 13 101 14 [1,7,12,10,0,4,0,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step435574 : Forces 13 101 16 [1,7,12,10,13,4,0,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435575 : Forces 13 101 16 [1,7,12,10,13,4,15,6,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step435576 : Forces 13 101 16 [1,7,12,10,13,4,0,6,15,9,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step411604 : Forces 13 101 15 [1,7,12,10,13,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435575⟩, True.intro⟩, step435576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364022 : Forces 13 101 14 [1,7,12,10,13,4,0,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411604
  decide +kernel

theorem step364023 : Forces 13 101 14 [1,7,12,10,0,4,13,6,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step364024 : Forces 13 101 14 [1,7,12,10,0,4,0,6,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step280387 : Forces 13 101 13 [1,7,12,10,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step364021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364022⟩, True.intro⟩, step364023⟩, True.intro⟩, step364024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364025 : Forces 13 101 14 [1,7,0,10,12,4,0,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435577 : Forces 13 101 16 [1,7,13,10,12,4,0,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435578 : Forces 13 101 16 [1,7,13,10,12,4,15,6,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step435579 : Forces 13 101 16 [1,7,13,10,12,4,0,6,15,9,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step411605 : Forces 13 101 15 [1,7,13,10,12,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435578⟩, True.intro⟩, step435579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364026 : Forces 13 101 14 [1,7,13,10,12,4,0,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411605
  decide +kernel

theorem step435580 : Forces 13 101 16 [1,7,0,10,12,4,13,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435581 : Forces 13 101 16 [1,7,15,10,12,4,13,6,0,9,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step435582 : Forces 13 101 16 [1,7,0,10,12,4,13,6,15,9,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step411606 : Forces 13 101 15 [1,7,0,10,12,4,13,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364027 : Forces 13 101 14 [1,7,0,10,12,4,13,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411606
  decide +kernel

theorem step364028 : Forces 13 101 14 [1,7,0,10,12,4,0,6,13,9,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step280388 : Forces 13 101 13 [1,7,0,10,12,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step364025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364027⟩, True.intro⟩, step364028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364029 : Forces 13 101 14 [1,7,0,10,0,4,12,6,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435583 : Forces 13 101 16 [1,7,13,10,0,4,12,6,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435584 : Forces 13 101 16 [1,7,13,10,15,4,12,6,0,9,2,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step435585 : Forces 13 101 16 [1,7,13,10,0,4,12,6,15,9,2,3] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step411607 : Forces 13 101 15 [1,7,13,10,0,4,12,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step435583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364030 : Forces 13 101 14 [1,7,13,10,0,4,12,6,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411607
  decide +kernel

theorem step364031 : Forces 13 101 14 [1,7,0,10,13,4,12,6,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step364032 : Forces 13 101 14 [1,7,0,10,0,4,12,6,13,9,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step280389 : Forces 13 101 13 [1,7,0,10,0,4,12,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step364029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364030⟩, True.intro⟩, step364031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280390 : Forces 13 101 13 [1,7,0,10,0,4,0,6,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step192207 : Forces 13 101 12 [1,7,0,10,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step280386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280387⟩, True.intro⟩, step280388⟩, True.intro⟩, step280389⟩, True.intro⟩, step280390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120642 : Forces 13 101 11 [1,7,0,10,0,4,0,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192207
  decide +kernel

theorem step120643 : Forces 13 101 11 [1,7,0,0,10,4,0,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120644 : Forces 13 101 11 [1,7,0,0,0,4,10,6,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120645 : Forces 13 101 11 [1,7,0,0,0,4,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step65679 : Forces 13 101 10 [1,7,0,0,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step120640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120641⟩, step120642⟩, step120643⟩, True.intro⟩, step120644⟩, True.intro⟩, step120645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31020 : Forces 13 101 9 [1,0,7,0,0,4,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step120646 : Forces 13 101 11 [1,8,7,0,0,4,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step192208 : Forces 13 101 12 [1,8,7,10,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step192209 : Forces 13 101 12 [1,8,7,10,11,4,0,6,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step192210 : Forces 13 101 12 [1,8,7,10,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step192211 : Forces 13 101 12 [1,8,7,10,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step192212 : Forces 13 101 12 [1,8,7,10,0,4,0,6,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120647 : Forces 13 101 11 [1,8,7,10,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192209⟩, True.intro⟩, step192210⟩, True.intro⟩, step192211⟩, step192212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192213 : Forces 13 101 12 [1,8,7,0,10,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step192214 : Forces 13 101 12 [1,8,7,11,10,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step192215 : Forces 13 101 12 [1,8,7,0,10,4,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step280391 : Forces 13 101 13 [1,8,7,0,10,4,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step280392 : Forces 13 101 13 [1,8,7,12,10,4,0,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280393 : Forces 13 101 13 [1,8,7,0,10,4,12,6,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step280394 : Forces 13 101 13 [1,8,7,0,10,4,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step192216 : Forces 13 101 12 [1,8,7,0,10,4,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step280391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280392⟩, True.intro⟩, True.intro⟩, step280393⟩, True.intro⟩, True.intro⟩, step280394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192217 : Forces 13 101 12 [1,8,7,0,10,4,0,6,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120648 : Forces 13 101 11 [1,8,7,0,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192214⟩, True.intro⟩, True.intro⟩, step192215⟩, True.intro⟩, step192216⟩, step192217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120649 : Forces 13 101 11 [1,8,7,0,0,4,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step120650 : Forces 13 101 11 [1,8,7,0,0,4,0,6,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step120651 : Forces 13 101 11 [1,8,7,0,0,4,0,6,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65680 : Forces 13 101 10 [1,8,7,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120647⟩, step120648⟩, True.intro⟩, step120649⟩, True.intro⟩, step120650⟩, step120651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31021 : Forces 13 101 9 [1,8,7,0,0,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65680
  decide +kernel

theorem step65681 : Forces 13 101 10 [1,0,7,8,0,4,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step192218 : Forces 13 101 12 [1,9,7,8,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step192219 : Forces 13 101 12 [1,9,7,8,11,4,0,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step192220 : Forces 13 101 12 [1,9,7,8,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step192221 : Forces 13 101 12 [1,9,7,8,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192222 : Forces 13 101 12 [1,9,7,8,0,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120652 : Forces 13 101 11 [1,9,7,8,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192219⟩, True.intro⟩, step192220⟩, True.intro⟩, step192221⟩, step192222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65682 : Forces 13 101 10 [1,9,7,8,0,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120652
  decide +kernel

theorem step65683 : Forces 13 101 10 [1,0,7,8,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65684 : Forces 13 101 10 [1,0,7,8,0,4,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65685 : Forces 13 101 10 [1,0,7,8,0,4,0,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step120653 : Forces 13 101 11 [1,0,7,8,0,4,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step120654 : Forces 13 101 11 [1,10,7,8,0,4,0,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step120655 : Forces 13 101 11 [1,0,7,8,10,4,0,6,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120656 : Forces 13 101 11 [1,0,7,8,0,4,10,6,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120657 : Forces 13 101 11 [1,0,7,8,0,4,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65686 : Forces 13 101 10 [1,0,7,8,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step120653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120654⟩, True.intro⟩, True.intro⟩, step120655⟩, True.intro⟩, step120656⟩, True.intro⟩, step120657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31022 : Forces 13 101 9 [1,0,7,8,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65682⟩, True.intro⟩, True.intro⟩, step65683⟩, True.intro⟩, step65684⟩, True.intro⟩, step65685⟩, step65686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65687 : Forces 13 101 10 [1,0,7,0,8,4,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step192223 : Forces 13 101 12 [1,9,7,0,8,4,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step192224 : Forces 13 101 12 [1,9,7,11,8,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step192225 : Forces 13 101 12 [1,9,7,0,8,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step192226 : Forces 13 101 12 [1,9,7,0,8,4,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step192227 : Forces 13 101 12 [1,9,7,0,8,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120658 : Forces 13 101 11 [1,9,7,0,8,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step192223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192224⟩, True.intro⟩, True.intro⟩, step192225⟩, True.intro⟩, step192226⟩, step192227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65688 : Forces 13 101 10 [1,9,7,0,8,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120658
  decide +kernel

theorem step65689 : Forces 13 101 10 [1,0,7,9,8,4,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65690 : Forces 13 101 10 [1,0,7,0,8,4,9,6,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65691 : Forces 13 101 10 [1,0,7,0,8,4,0,6,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step120659 : Forces 13 101 11 [1,0,7,0,8,4,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step120660 : Forces 13 101 11 [1,10,7,0,8,4,0,6,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step120661 : Forces 13 101 11 [1,0,7,10,8,4,0,6,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step120662 : Forces 13 101 11 [1,0,7,0,8,4,10,6,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120663 : Forces 13 101 11 [1,0,7,0,8,4,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step65692 : Forces 13 101 10 [1,0,7,0,8,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step120659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120660⟩, True.intro⟩, step120661⟩, True.intro⟩, True.intro⟩, step120662⟩, True.intro⟩, step120663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31023 : Forces 13 101 9 [1,0,7,0,8,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65688⟩, True.intro⟩, step65689⟩, True.intro⟩, True.intro⟩, step65690⟩, True.intro⟩, step65691⟩, step65692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31024 : Forces 13 101 9 [1,0,7,0,0,4,8,6,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step65693 : Forces 13 101 10 [1,0,7,0,0,4,0,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step192228 : Forces 13 101 12 [1,9,7,0,0,4,0,6,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280395 : Forces 13 101 13 [1,9,7,11,0,4,0,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280396 : Forces 13 101 13 [1,9,7,11,12,4,0,6,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step280397 : Forces 13 101 13 [1,9,7,11,0,4,12,6,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step280398 : Forces 13 101 13 [1,9,7,11,0,4,0,6,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192229 : Forces 13 101 12 [1,9,7,11,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step280395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280396⟩, True.intro⟩, step280397⟩, True.intro⟩, True.intro⟩, step280398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280399 : Forces 13 101 13 [1,9,7,0,11,4,0,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step280400 : Forces 13 101 13 [1,9,7,12,11,4,0,6,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280401 : Forces 13 101 13 [1,9,7,0,11,4,12,6,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step280402 : Forces 13 101 13 [1,9,7,0,11,4,0,6,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192230 : Forces 13 101 12 [1,9,7,0,11,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step280399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280400⟩, True.intro⟩, True.intro⟩, step280401⟩, True.intro⟩, True.intro⟩, step280402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192231 : Forces 13 101 12 [1,9,7,0,0,4,11,6,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step192232 : Forces 13 101 12 [1,9,7,0,0,4,0,6,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120664 : Forces 13 101 11 [1,9,7,0,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step192228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192229⟩, step192230⟩, True.intro⟩, step192231⟩, True.intro⟩, True.intro⟩, step192232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65694 : Forces 13 101 10 [1,9,7,0,0,4,0,6,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120664
  decide +kernel

theorem step120665 : Forces 13 101 11 [1,0,7,9,0,4,0,6,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step280403 : Forces 13 101 13 [1,10,7,9,0,4,0,6,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280404 : Forces 13 101 13 [1,10,7,9,12,4,0,6,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step280405 : Forces 13 101 13 [1,10,7,9,0,4,12,6,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step280406 : Forces 13 101 13 [1,10,7,9,0,4,0,6,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192233 : Forces 13 101 12 [1,10,7,9,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step280403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280404⟩, True.intro⟩, step280405⟩, True.intro⟩, True.intro⟩, step280406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120666 : Forces 13 101 11 [1,10,7,9,0,4,0,6,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step192233
  decide +kernel

theorem step120667 : Forces 13 101 11 [1,0,7,9,10,4,0,6,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step120668 : Forces 13 101 11 [1,0,7,9,0,4,10,6,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step120669 : Forces 13 101 11 [1,0,7,9,0,4,0,6,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65695 : Forces 13 101 10 [1,0,7,9,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step120665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120666⟩, True.intro⟩, True.intro⟩, step120667⟩, True.intro⟩, step120668⟩, True.intro⟩, True.intro⟩, step120669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65696 : Forces 13 101 10 [1,0,7,0,9,4,0,6,8,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step65697 : Forces 13 101 10 [1,0,7,0,0,4,9,6,8,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c4d120831a3082),(1022,p 0x629434910830e1882),(114,p 0x529434910830e1882),(454,p 0x10840a1082)] ?_
  decide +kernel

theorem step65698 : Forces 13 101 10 [1,0,7,0,0,4,0,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step31025 : Forces 13 101 9 [1,0,7,0,0,4,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step65693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65694⟩, True.intro⟩, step65695⟩, step65696⟩, True.intro⟩, step65697⟩, True.intro⟩, True.intro⟩, step65698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65699 : Forces 13 101 10 [1,0,7,0,0,4,0,6,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step65700 : Forces 13 101 10 [1,9,7,0,0,4,0,6,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step192234 : Forces 13 101 12 [1,0,7,9,0,4,0,6,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step192235 : Forces 13 101 12 [1,11,7,9,0,4,0,6,0,8,2,3] [] Required := by
  refine priced 8 [(1,p 0x192d282241cc3c62902946),(1,p 0x4a52447398314a)] ?_
  decide +kernel

theorem step192236 : Forces 13 101 12 [1,0,7,9,11,4,0,6,0,8,2,3] [] Required := by
  refine priced 9999 [(385,p 0x3262504c939841ca1ce4162882),(384,p 0x32525044839841ca1ce4122082),(769,p 0x1925282241cc1ce5122082)] ?_
  decide +kernel

theorem step192237 : Forces 13 101 12 [1,0,7,9,0,4,11,6,0,8,2,3] [] Required := by
  refine priced 10000 [(588,p 0x64c4a04a4e252622394818a3122082),(294,p 0x64c4a04a4e252622314818a3122082),(1177,p 0x4a5218a50e1882)] ?_
  decide +kernel

theorem step192238 : Forces 13 101 12 [1,0,7,9,0,4,0,6,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step120670 : Forces 13 101 11 [1,0,7,9,0,4,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step192234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192235⟩, True.intro⟩, True.intro⟩, step192236⟩, True.intro⟩, step192237⟩, True.intro⟩, step192238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65701 : Forces 13 101 10 [1,0,7,9,0,4,0,6,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step120670
  decide +kernel

theorem step65702 : Forces 13 101 10 [1,0,7,0,9,4,0,6,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step65703 : Forces 13 101 10 [1,0,7,0,0,4,9,6,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step65704 : Forces 13 101 10 [1,0,7,0,0,4,0,6,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31026 : Forces 13 101 9 [1,0,7,0,0,4,0,6,0,8,2,3] [] Required := by
  refine splitGap ?_ step65699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65700⟩, True.intro⟩, step65701⟩, step65702⟩, True.intro⟩, step65703⟩, True.intro⟩, step65704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14138 : Forces 13 101 8 [1,0,7,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31021⟩, True.intro⟩, step31022⟩, step31023⟩, True.intro⟩, step31024⟩, True.intro⟩, step31025⟩, step31026⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
