import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131812 : Forces 13 101 11 [1,3,0,0,0,6,0,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step207398 : Forces 13 101 12 [1,3,10,0,0,6,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step299178 : Forces 13 101 13 [1,3,10,11,0,6,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437730 : Forces 13 101 16 [1,3,10,11,12,6,0,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437731 : Forces 13 101 16 [1,3,10,11,12,6,15,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step437732 : Forces 13 101 16 [1,3,10,11,12,6,0,9,8,15,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step416982 : Forces 13 101 15 [1,3,10,11,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step437730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437731⟩, True.intro⟩, True.intro⟩, step437732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375072 : Forces 13 101 14 [1,3,10,11,12,6,0,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416982
  decide +kernel

theorem step299179 : Forces 13 101 13 [1,3,10,11,12,6,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375072
  decide +kernel

theorem step299180 : Forces 13 101 13 [1,3,10,11,0,6,12,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step299181 : Forces 13 101 13 [1,3,10,11,0,6,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207399 : Forces 13 101 12 [1,3,10,11,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299179⟩, True.intro⟩, step299180⟩, True.intro⟩, True.intro⟩, step299181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207400 : Forces 13 101 12 [1,3,10,0,11,6,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step207401 : Forces 13 101 12 [1,3,10,0,0,6,11,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step207402 : Forces 13 101 12 [1,3,10,0,0,6,0,9,8,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step131813 : Forces 13 101 11 [1,3,10,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207399⟩, step207400⟩, True.intro⟩, step207401⟩, True.intro⟩, True.intro⟩, step207402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207403 : Forces 13 101 12 [1,3,0,10,0,6,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299182 : Forces 13 101 13 [1,3,11,10,0,6,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step375073 : Forces 13 101 14 [1,3,11,10,12,6,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375074 : Forces 13 101 14 [1,3,11,10,12,6,13,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step375075 : Forces 13 101 14 [1,3,11,10,12,6,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299183 : Forces 13 101 13 [1,3,11,10,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step375073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375074⟩, True.intro⟩, True.intro⟩, step375075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299184 : Forces 13 101 13 [1,3,11,10,0,6,12,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step299185 : Forces 13 101 13 [1,3,11,10,0,6,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207404 : Forces 13 101 12 [1,3,11,10,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299183⟩, True.intro⟩, step299184⟩, True.intro⟩, True.intro⟩, step299185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207405 : Forces 13 101 12 [1,3,0,10,11,6,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step207406 : Forces 13 101 12 [1,3,0,10,0,6,11,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step299186 : Forces 13 101 13 [1,3,0,10,0,6,0,9,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299187 : Forces 13 101 13 [1,3,12,10,0,6,0,9,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299188 : Forces 13 101 13 [1,3,0,10,12,6,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step299189 : Forces 13 101 13 [1,3,0,10,0,6,12,9,8,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207407 : Forces 13 101 12 [1,3,0,10,0,6,0,9,8,11,5,2] [] Required := by
  refine splitGap ?_ step299186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299187⟩, True.intro⟩, step299188⟩, True.intro⟩, step299189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131814 : Forces 13 101 11 [1,3,0,10,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207404⟩, True.intro⟩, step207405⟩, True.intro⟩, step207406⟩, True.intro⟩, True.intro⟩, step207407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207408 : Forces 13 101 12 [1,3,0,0,10,6,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step299190 : Forces 13 101 13 [1,3,11,0,10,6,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step375076 : Forces 13 101 14 [1,3,11,12,10,6,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375077 : Forces 13 101 14 [1,3,11,12,10,6,13,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step375078 : Forces 13 101 14 [1,3,11,12,10,6,0,9,8,13,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step299191 : Forces 13 101 13 [1,3,11,12,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step375076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375077⟩, True.intro⟩, True.intro⟩, step375078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375079 : Forces 13 101 14 [1,3,11,0,10,6,12,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375080 : Forces 13 101 14 [1,3,11,13,10,6,12,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375081 : Forces 13 101 14 [1,3,11,0,10,6,12,9,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step299192 : Forces 13 101 13 [1,3,11,0,10,6,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step375079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299193 : Forces 13 101 13 [1,3,11,0,10,6,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207409 : Forces 13 101 12 [1,3,11,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299191⟩, True.intro⟩, True.intro⟩, step299192⟩, True.intro⟩, True.intro⟩, step299193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299194 : Forces 13 101 13 [1,3,0,11,10,6,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step299195 : Forces 13 101 13 [1,3,12,11,10,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step299196 : Forces 13 101 13 [1,3,0,11,10,6,12,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299197 : Forces 13 101 13 [1,3,0,11,10,6,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207410 : Forces 13 101 12 [1,3,0,11,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299196⟩, True.intro⟩, True.intro⟩, step299197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207411 : Forces 13 101 12 [1,3,0,0,10,6,11,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step207412 : Forces 13 101 12 [1,3,0,0,10,6,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131815 : Forces 13 101 11 [1,3,0,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207409⟩, step207410⟩, True.intro⟩, True.intro⟩, step207411⟩, True.intro⟩, True.intro⟩, step207412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207413 : Forces 13 101 12 [1,3,0,0,0,6,10,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step299198 : Forces 13 101 13 [1,3,11,0,0,6,10,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step299199 : Forces 13 101 13 [1,3,11,12,0,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375082 : Forces 13 101 14 [1,3,11,0,12,6,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375083 : Forces 13 101 14 [1,3,11,13,12,6,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step375084 : Forces 13 101 14 [1,3,11,0,12,6,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299200 : Forces 13 101 13 [1,3,11,0,12,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step375082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299201 : Forces 13 101 13 [1,3,11,0,0,6,10,9,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207414 : Forces 13 101 12 [1,3,11,0,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299199⟩, step299200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299202 : Forces 13 101 13 [1,3,0,11,0,6,10,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299203 : Forces 13 101 13 [1,3,12,11,0,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375085 : Forces 13 101 14 [1,3,0,11,12,6,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375086 : Forces 13 101 14 [1,3,13,11,12,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375087 : Forces 13 101 14 [1,3,0,11,12,6,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step299204 : Forces 13 101 13 [1,3,0,11,12,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step375085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299205 : Forces 13 101 13 [1,3,0,11,0,6,10,9,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207415 : Forces 13 101 12 [1,3,0,11,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299203⟩, True.intro⟩, step299204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207416 : Forces 13 101 12 [1,3,0,0,11,6,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step207417 : Forces 13 101 12 [1,3,0,0,0,6,10,9,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131816 : Forces 13 101 11 [1,3,0,0,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207414⟩, step207415⟩, step207416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131817 : Forces 13 101 11 [1,3,0,0,0,6,0,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72577 : Forces 13 101 10 [1,3,0,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step131812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131813⟩, step131814⟩, step131815⟩, True.intro⟩, step131816⟩, True.intro⟩, True.intro⟩, step131817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131818 : Forces 13 101 11 [1,3,0,0,0,6,0,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131819 : Forces 13 101 11 [1,3,10,0,0,6,0,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step207418 : Forces 13 101 12 [1,3,0,10,0,6,0,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207419 : Forces 13 101 12 [1,3,11,10,0,6,0,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step207420 : Forces 13 101 12 [1,3,0,10,11,6,0,0,8,9,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step207421 : Forces 13 101 12 [1,3,0,10,0,6,11,0,8,9,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step299206 : Forces 13 101 13 [1,3,0,10,0,6,0,11,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299207 : Forces 13 101 13 [1,3,12,10,0,6,0,11,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299208 : Forces 13 101 13 [1,3,0,10,12,6,0,11,8,9,5,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step375088 : Forces 13 101 14 [1,3,0,10,0,6,12,11,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375089 : Forces 13 101 14 [1,3,13,10,0,6,12,11,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375090 : Forces 13 101 14 [1,3,0,10,13,6,12,11,8,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step299209 : Forces 13 101 13 [1,3,0,10,0,6,12,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step375088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375089⟩, True.intro⟩, step375090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207422 : Forces 13 101 12 [1,3,0,10,0,6,0,11,8,9,5,2] [] Required := by
  refine splitGap ?_ step299206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299207⟩, True.intro⟩, step299208⟩, True.intro⟩, step299209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131820 : Forces 13 101 11 [1,3,0,10,0,6,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step207418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207419⟩, True.intro⟩, step207420⟩, True.intro⟩, step207421⟩, step207422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131821 : Forces 13 101 11 [1,3,0,0,10,6,0,0,8,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step131822 : Forces 13 101 11 [1,3,0,0,0,6,10,0,8,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step207423 : Forces 13 101 12 [1,3,0,0,0,6,0,10,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step207424 : Forces 13 101 12 [1,3,11,0,0,6,0,10,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step207425 : Forces 13 101 12 [1,3,0,11,0,6,0,10,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step207426 : Forces 13 101 12 [1,3,0,0,11,6,0,10,8,9,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step207427 : Forces 13 101 12 [1,3,0,0,0,6,11,10,8,9,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step131823 : Forces 13 101 11 [1,3,0,0,0,6,0,10,8,9,5,2] [] Required := by
  refine splitGap ?_ step207423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207424⟩, step207425⟩, step207426⟩, True.intro⟩, step207427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72578 : Forces 13 101 10 [1,3,0,0,0,6,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step131818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131819⟩, step131820⟩, step131821⟩, True.intro⟩, step131822⟩, step131823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72579 : Forces 13 101 10 [1,3,0,0,0,6,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72580 : Forces 13 101 10 [1,3,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step131824 : Forces 13 101 11 [1,3,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131825 : Forces 13 101 11 [1,3,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step207428 : Forces 13 101 12 [1,3,0,9,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step207429 : Forces 13 101 12 [1,3,11,9,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299210 : Forces 13 101 13 [1,3,0,9,10,6,11,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299211 : Forces 13 101 13 [1,3,12,9,10,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416983 : Forces 13 101 15 [1,3,0,9,10,6,11,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416984 : Forces 13 101 15 [1,3,14,9,10,6,11,12,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step416985 : Forces 13 101 15 [1,3,0,9,10,6,11,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375091 : Forces 13 101 14 [1,3,0,9,10,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step416983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299212 : Forces 13 101 13 [1,3,0,9,10,6,11,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375091
  decide +kernel

theorem step299213 : Forces 13 101 13 [1,3,0,9,10,6,11,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207430 : Forces 13 101 12 [1,3,0,9,10,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step299210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299212⟩, step299213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299214 : Forces 13 101 13 [1,3,0,9,10,6,0,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step299215 : Forces 13 101 13 [1,3,12,9,10,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416986 : Forces 13 101 15 [1,3,0,9,10,6,12,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416987 : Forces 13 101 15 [1,3,14,9,10,6,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step416988 : Forces 13 101 15 [1,3,0,9,10,6,12,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375092 : Forces 13 101 14 [1,3,0,9,10,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step416986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299216 : Forces 13 101 13 [1,3,0,9,10,6,12,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375092
  decide +kernel

theorem step299217 : Forces 13 101 13 [1,3,0,9,10,6,0,11,12,8,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step207431 : Forces 13 101 12 [1,3,0,9,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step299214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299216⟩, True.intro⟩, step299217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207432 : Forces 13 101 12 [1,3,0,9,10,6,0,0,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step131826 : Forces 13 101 11 [1,3,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step207428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207430⟩, step207431⟩, step207432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207433 : Forces 13 101 12 [1,3,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step207434 : Forces 13 101 12 [1,3,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299218 : Forces 13 101 13 [1,3,0,9,11,6,10,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299219 : Forces 13 101 13 [1,3,12,9,11,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416989 : Forces 13 101 15 [1,3,0,9,11,6,10,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416990 : Forces 13 101 15 [1,3,14,9,11,6,10,12,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step416991 : Forces 13 101 15 [1,3,0,9,11,6,10,12,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step375093 : Forces 13 101 14 [1,3,0,9,11,6,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step416989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299220 : Forces 13 101 13 [1,3,0,9,11,6,10,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375093
  decide +kernel

theorem step299221 : Forces 13 101 13 [1,3,0,9,11,6,10,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207435 : Forces 13 101 12 [1,3,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step299218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299220⟩, step299221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299222 : Forces 13 101 13 [1,3,0,9,0,6,10,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299223 : Forces 13 101 13 [1,3,12,9,0,6,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299224 : Forces 13 101 13 [1,3,0,9,12,6,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299225 : Forces 13 101 13 [1,3,0,9,0,6,10,11,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step207436 : Forces 13 101 12 [1,3,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step299222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299223⟩, True.intro⟩, step299224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299226 : Forces 13 101 13 [1,3,0,9,0,6,10,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299227 : Forces 13 101 13 [1,3,12,9,0,6,10,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416992 : Forces 13 101 15 [1,3,0,9,12,6,10,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step416993 : Forces 13 101 15 [1,3,14,9,12,6,10,0,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step416994 : Forces 13 101 15 [1,3,0,9,12,6,10,14,11,8,5,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step375094 : Forces 13 101 14 [1,3,0,9,12,6,10,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step416992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299228 : Forces 13 101 13 [1,3,0,9,12,6,10,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375094
  decide +kernel

theorem step416995 : Forces 13 101 15 [1,3,0,9,0,6,10,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step416996 : Forces 13 101 15 [1,3,14,9,0,6,10,12,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step416997 : Forces 13 101 15 [1,3,0,9,14,6,10,12,11,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step375095 : Forces 13 101 14 [1,3,0,9,0,6,10,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step416995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416996⟩, True.intro⟩, step416997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299229 : Forces 13 101 13 [1,3,0,9,0,6,10,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375095
  decide +kernel

theorem step207437 : Forces 13 101 12 [1,3,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step299226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299227⟩, True.intro⟩, step299228⟩, True.intro⟩, True.intro⟩, step299229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131827 : Forces 13 101 11 [1,3,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step207433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207434⟩, True.intro⟩, step207435⟩, True.intro⟩, True.intro⟩, step207436⟩, step207437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207438 : Forces 13 101 12 [1,3,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207439 : Forces 13 101 12 [1,3,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299230 : Forces 13 101 13 [1,3,0,9,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step299231 : Forces 13 101 13 [1,3,12,9,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416998 : Forces 13 101 15 [1,3,0,9,11,6,12,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416999 : Forces 13 101 15 [1,3,14,9,11,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step417000 : Forces 13 101 15 [1,3,0,9,11,6,12,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step375096 : Forces 13 101 14 [1,3,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step416998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299232 : Forces 13 101 13 [1,3,0,9,11,6,12,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375096
  decide +kernel

theorem step299233 : Forces 13 101 13 [1,3,0,9,11,6,0,10,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step207440 : Forces 13 101 12 [1,3,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step299230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299232⟩, True.intro⟩, step299233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299234 : Forces 13 101 13 [1,3,0,9,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299235 : Forces 13 101 13 [1,3,12,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299236 : Forces 13 101 13 [1,3,0,9,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299237 : Forces 13 101 13 [1,3,0,9,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step207441 : Forces 13 101 12 [1,3,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step299234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299235⟩, True.intro⟩, step299236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299238 : Forces 13 101 13 [1,3,0,9,0,6,0,10,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299239 : Forces 13 101 13 [1,3,12,9,0,6,0,10,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299240 : Forces 13 101 13 [1,3,0,9,12,6,0,10,11,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step417001 : Forces 13 101 15 [1,3,0,9,0,6,12,10,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417002 : Forces 13 101 15 [1,3,14,9,0,6,12,10,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step417003 : Forces 13 101 15 [1,3,0,9,14,6,12,10,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step375097 : Forces 13 101 14 [1,3,0,9,0,6,12,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step417001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417002⟩, True.intro⟩, step417003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299241 : Forces 13 101 13 [1,3,0,9,0,6,12,10,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375097
  decide +kernel

theorem step207442 : Forces 13 101 12 [1,3,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step299238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299239⟩, True.intro⟩, step299240⟩, True.intro⟩, step299241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131828 : Forces 13 101 11 [1,3,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step207438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207439⟩, True.intro⟩, step207440⟩, True.intro⟩, step207441⟩, True.intro⟩, step207442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207443 : Forces 13 101 12 [1,3,0,9,0,6,0,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207444 : Forces 13 101 12 [1,3,11,9,0,6,0,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299242 : Forces 13 101 13 [1,3,0,9,11,6,0,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step299243 : Forces 13 101 13 [1,3,12,9,11,6,0,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299244 : Forces 13 101 13 [1,3,0,9,11,6,12,0,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step417004 : Forces 13 101 15 [1,3,0,9,11,6,0,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step417005 : Forces 13 101 15 [1,3,14,9,11,6,0,12,10,8,5,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step417006 : Forces 13 101 15 [1,3,0,9,11,6,14,12,10,8,5,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step375098 : Forces 13 101 14 [1,3,0,9,11,6,0,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step417004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299245 : Forces 13 101 13 [1,3,0,9,11,6,0,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375098
  decide +kernel

theorem step207445 : Forces 13 101 12 [1,3,0,9,11,6,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step299242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299244⟩, step299245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299246 : Forces 13 101 13 [1,3,0,9,0,6,11,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299247 : Forces 13 101 13 [1,3,12,9,0,6,11,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299248 : Forces 13 101 13 [1,3,0,9,12,6,11,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step299249 : Forces 13 101 13 [1,3,0,9,0,6,11,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step207446 : Forces 13 101 12 [1,3,0,9,0,6,11,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step299246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299247⟩, True.intro⟩, step299248⟩, True.intro⟩, True.intro⟩, step299249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299250 : Forces 13 101 13 [1,3,0,9,0,6,0,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299251 : Forces 13 101 13 [1,3,12,9,0,6,0,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299252 : Forces 13 101 13 [1,3,0,9,12,6,0,11,10,8,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step299253 : Forces 13 101 13 [1,3,0,9,0,6,12,11,10,8,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step207447 : Forces 13 101 12 [1,3,0,9,0,6,0,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step299250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299251⟩, True.intro⟩, step299252⟩, True.intro⟩, step299253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131829 : Forces 13 101 11 [1,3,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step207443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207444⟩, True.intro⟩, step207445⟩, True.intro⟩, step207446⟩, step207447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72581 : Forces 13 101 10 [1,3,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step131824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131825⟩, True.intro⟩, step131826⟩, True.intro⟩, step131827⟩, step131828⟩, step131829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72582 : Forces 13 101 10 [1,3,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step72583 : Forces 13 101 10 [1,3,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step131830 : Forces 13 101 11 [1,3,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131831 : Forces 13 101 11 [1,3,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step207448 : Forces 13 101 12 [1,3,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207449 : Forces 13 101 12 [1,3,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299254 : Forces 13 101 13 [1,3,0,10,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step299255 : Forces 13 101 13 [1,3,12,10,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299256 : Forces 13 101 13 [1,3,0,10,11,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299257 : Forces 13 101 13 [1,3,0,10,11,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step207450 : Forces 13 101 12 [1,3,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step299254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299256⟩, True.intro⟩, step299257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299258 : Forces 13 101 13 [1,3,0,10,0,6,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299259 : Forces 13 101 13 [1,3,12,10,0,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417007 : Forces 13 101 15 [1,3,0,10,12,6,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417008 : Forces 13 101 15 [1,3,14,10,12,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step417009 : Forces 13 101 15 [1,3,0,10,12,6,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step375099 : Forces 13 101 14 [1,3,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step417007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299260 : Forces 13 101 13 [1,3,0,10,12,6,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375099
  decide +kernel

theorem step299261 : Forces 13 101 13 [1,3,0,10,0,6,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step207451 : Forces 13 101 12 [1,3,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step299258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299259⟩, True.intro⟩, step299260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299262 : Forces 13 101 13 [1,3,0,10,0,6,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299263 : Forces 13 101 13 [1,3,12,10,0,6,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299264 : Forces 13 101 13 [1,3,0,10,12,6,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step417010 : Forces 13 101 15 [1,3,0,10,0,6,12,9,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417011 : Forces 13 101 15 [1,3,14,10,0,6,12,9,11,8,5,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step417012 : Forces 13 101 15 [1,3,0,10,14,6,12,9,11,8,5,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step375100 : Forces 13 101 14 [1,3,0,10,0,6,12,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step417010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417011⟩, True.intro⟩, step417012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299265 : Forces 13 101 13 [1,3,0,10,0,6,12,9,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375100
  decide +kernel

theorem step207452 : Forces 13 101 12 [1,3,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step299262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299263⟩, True.intro⟩, step299264⟩, True.intro⟩, step299265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131832 : Forces 13 101 11 [1,3,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step207448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207449⟩, True.intro⟩, step207450⟩, True.intro⟩, step207451⟩, True.intro⟩, step207452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207453 : Forces 13 101 12 [1,3,0,0,10,6,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step207454 : Forces 13 101 12 [1,3,11,0,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299266 : Forces 13 101 13 [1,3,0,11,10,6,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step299267 : Forces 13 101 13 [1,3,12,11,10,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299268 : Forces 13 101 13 [1,3,0,11,10,6,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299269 : Forces 13 101 13 [1,3,0,11,10,6,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step207455 : Forces 13 101 12 [1,3,0,11,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step299266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299268⟩, True.intro⟩, step299269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299270 : Forces 13 101 13 [1,3,0,0,10,6,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step299271 : Forces 13 101 13 [1,3,12,0,10,6,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417013 : Forces 13 101 15 [1,3,0,12,10,6,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417014 : Forces 13 101 15 [1,3,14,12,10,6,11,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step417015 : Forces 13 101 15 [1,3,0,12,10,6,11,9,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step375101 : Forces 13 101 14 [1,3,0,12,10,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step417013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299272 : Forces 13 101 13 [1,3,0,12,10,6,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375101
  decide +kernel

theorem step299273 : Forces 13 101 13 [1,3,0,0,10,6,11,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207456 : Forces 13 101 12 [1,3,0,0,10,6,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step299270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299271⟩, step299272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299274 : Forces 13 101 13 [1,3,0,0,10,6,0,9,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step299275 : Forces 13 101 13 [1,3,12,0,10,6,0,9,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299276 : Forces 13 101 13 [1,3,0,12,10,6,0,9,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step299277 : Forces 13 101 13 [1,3,0,0,10,6,12,9,11,8,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step207457 : Forces 13 101 12 [1,3,0,0,10,6,0,9,11,8,5,2] [] Required := by
  refine splitGap ?_ step299274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299275⟩, step299276⟩, True.intro⟩, True.intro⟩, step299277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131833 : Forces 13 101 11 [1,3,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step207453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207454⟩, step207455⟩, True.intro⟩, True.intro⟩, step207456⟩, True.intro⟩, step207457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207458 : Forces 13 101 12 [1,3,0,0,0,6,10,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step207459 : Forces 13 101 12 [1,3,11,0,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299278 : Forces 13 101 13 [1,3,0,11,0,6,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299279 : Forces 13 101 13 [1,3,12,11,0,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417016 : Forces 13 101 15 [1,3,0,11,12,6,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417017 : Forces 13 101 15 [1,3,14,11,12,6,10,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step417018 : Forces 13 101 15 [1,3,0,11,12,6,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step375102 : Forces 13 101 14 [1,3,0,11,12,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step417016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299280 : Forces 13 101 13 [1,3,0,11,12,6,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375102
  decide +kernel

theorem step299281 : Forces 13 101 13 [1,3,0,11,0,6,10,9,12,8,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step207460 : Forces 13 101 12 [1,3,0,11,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step299278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299279⟩, True.intro⟩, step299280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299282 : Forces 13 101 13 [1,3,0,0,11,6,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step299283 : Forces 13 101 13 [1,3,12,0,11,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417019 : Forces 13 101 15 [1,3,0,12,11,6,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417020 : Forces 13 101 15 [1,3,14,12,11,6,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step417021 : Forces 13 101 15 [1,3,0,12,11,6,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step375103 : Forces 13 101 14 [1,3,0,12,11,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step417019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299284 : Forces 13 101 13 [1,3,0,12,11,6,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375103
  decide +kernel

theorem step299285 : Forces 13 101 13 [1,3,0,0,11,6,10,9,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207461 : Forces 13 101 12 [1,3,0,0,11,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step299282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299283⟩, step299284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207462 : Forces 13 101 12 [1,3,0,0,0,6,10,9,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131834 : Forces 13 101 11 [1,3,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step207458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207459⟩, step207460⟩, step207461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207463 : Forces 13 101 12 [1,3,0,0,0,6,0,9,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step207464 : Forces 13 101 12 [1,3,11,0,0,6,0,9,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299286 : Forces 13 101 13 [1,3,0,11,0,6,0,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299287 : Forces 13 101 13 [1,3,12,11,0,6,0,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299288 : Forces 13 101 13 [1,3,0,11,12,6,0,9,10,8,5,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step299289 : Forces 13 101 13 [1,3,0,11,0,6,12,9,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step207465 : Forces 13 101 12 [1,3,0,11,0,6,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step299286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299287⟩, True.intro⟩, step299288⟩, True.intro⟩, step299289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299290 : Forces 13 101 13 [1,3,0,0,11,6,0,9,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step299291 : Forces 13 101 13 [1,3,12,0,11,6,0,9,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299292 : Forces 13 101 13 [1,3,0,12,11,6,0,9,10,8,5,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step299293 : Forces 13 101 13 [1,3,0,0,11,6,12,9,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step207466 : Forces 13 101 12 [1,3,0,0,11,6,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step299290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299291⟩, step299292⟩, True.intro⟩, True.intro⟩, step299293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207467 : Forces 13 101 12 [1,3,0,0,0,6,11,9,10,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x44f24418820c2),(953,p 0x3cd24418820c2),(476,p 0x3cb1c318818c2)] ?_
  decide +kernel

theorem step131835 : Forces 13 101 11 [1,3,0,0,0,6,0,9,10,8,5,2] [] Required := by
  refine splitGap ?_ step207463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207464⟩, step207465⟩, step207466⟩, True.intro⟩, step207467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72584 : Forces 13 101 10 [1,3,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131831⟩, step131832⟩, step131833⟩, True.intro⟩, step131834⟩, True.intro⟩, step131835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131836 : Forces 13 101 11 [1,3,0,0,0,6,0,0,9,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131837 : Forces 13 101 11 [1,3,10,0,0,6,0,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step207468 : Forces 13 101 12 [1,3,0,10,0,6,0,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207469 : Forces 13 101 12 [1,3,11,10,0,6,0,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step207470 : Forces 13 101 12 [1,3,0,10,11,6,0,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step207471 : Forces 13 101 12 [1,3,0,10,0,6,11,0,9,8,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step299294 : Forces 13 101 13 [1,3,0,10,0,6,0,11,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299295 : Forces 13 101 13 [1,3,12,10,0,6,0,11,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299296 : Forces 13 101 13 [1,3,0,10,12,6,0,11,9,8,5,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step299297 : Forces 13 101 13 [1,3,0,10,0,6,12,11,9,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step207472 : Forces 13 101 12 [1,3,0,10,0,6,0,11,9,8,5,2] [] Required := by
  refine splitGap ?_ step299294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299295⟩, True.intro⟩, step299296⟩, True.intro⟩, step299297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131838 : Forces 13 101 11 [1,3,0,10,0,6,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step207468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207469⟩, True.intro⟩, step207470⟩, True.intro⟩, step207471⟩, step207472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207473 : Forces 13 101 12 [1,3,0,0,10,6,0,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step207474 : Forces 13 101 12 [1,3,11,0,10,6,0,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299298 : Forces 13 101 13 [1,3,0,11,10,6,0,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step299299 : Forces 13 101 13 [1,3,12,11,10,6,0,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417022 : Forces 13 101 15 [1,3,0,11,10,6,12,0,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step417023 : Forces 13 101 15 [1,3,14,11,10,6,12,0,9,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step450917 : Forces 13 101 20 [1,3,0,11,10,6,12,14,9,8,5,2] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450918 : Forces 13 101 20 [1,3,19,11,10,6,12,14,9,8,5,2] [] Required := by
  refine collision 1 3 8 11 22 ?_
  decide +kernel

theorem step450629 : Forces 13 101 19 [1,3,0,11,10,6,12,14,9,8,5,2] [] Required := by
  refine splitGap ?_ step450917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449752 : Forces 13 101 18 [1,3,0,11,10,6,12,14,9,8,5,2] [] Required := by
  refine advance 5 7 ?_ step450629
  decide +kernel

theorem step446250 : Forces 13 101 17 [1,3,0,11,10,6,12,14,9,8,5,2] [] Required := by
  refine advance 8 10 ?_ step449752
  decide +kernel

theorem step437733 : Forces 13 101 16 [1,3,0,11,10,6,12,14,9,8,5,2] [] Required := by
  refine advance 4 6 ?_ step446250
  decide +kernel

theorem step417024 : Forces 13 101 15 [1,3,0,11,10,6,12,14,9,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437733
  decide +kernel

theorem step375104 : Forces 13 101 14 [1,3,0,11,10,6,12,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step417022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299300 : Forces 13 101 13 [1,3,0,11,10,6,12,0,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375104
  decide +kernel

theorem step299301 : Forces 13 101 13 [1,3,0,11,10,6,0,12,9,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step207475 : Forces 13 101 12 [1,3,0,11,10,6,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step299298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299300⟩, step299301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207476 : Forces 13 101 12 [1,3,0,0,10,6,11,0,9,8,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step207477 : Forces 13 101 12 [1,3,0,0,10,6,0,11,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step131839 : Forces 13 101 11 [1,3,0,0,10,6,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step207473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207474⟩, step207475⟩, True.intro⟩, True.intro⟩, step207476⟩, step207477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207478 : Forces 13 101 12 [1,3,0,0,0,6,10,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step207479 : Forces 13 101 12 [1,3,11,0,0,6,10,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299302 : Forces 13 101 13 [1,3,0,11,0,6,10,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299303 : Forces 13 101 13 [1,3,12,11,0,6,10,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417025 : Forces 13 101 15 [1,3,0,11,12,6,10,0,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step417026 : Forces 13 101 15 [1,3,14,11,12,6,10,0,9,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step417027 : Forces 13 101 15 [1,3,0,11,12,6,10,14,9,8,5,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step375105 : Forces 13 101 14 [1,3,0,11,12,6,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step417025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299304 : Forces 13 101 13 [1,3,0,11,12,6,10,0,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375105
  decide +kernel

theorem step299305 : Forces 13 101 13 [1,3,0,11,0,6,10,12,9,8,5,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step207480 : Forces 13 101 12 [1,3,0,11,0,6,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step299302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299303⟩, True.intro⟩, step299304⟩, True.intro⟩, True.intro⟩, step299305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207481 : Forces 13 101 12 [1,3,0,0,11,6,10,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step207482 : Forces 13 101 12 [1,3,0,0,0,6,10,11,9,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x44f24418820c2),(953,p 0x3cd24418820c2),(476,p 0x3cb1c318818c2)] ?_
  decide +kernel

theorem step131840 : Forces 13 101 11 [1,3,0,0,0,6,10,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step207478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207479⟩, step207480⟩, step207481⟩, True.intro⟩, True.intro⟩, step207482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131841 : Forces 13 101 11 [1,3,0,0,0,6,0,10,9,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step72585 : Forces 13 101 10 [1,3,0,0,0,6,0,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step131836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131837⟩, step131838⟩, step131839⟩, True.intro⟩, step131840⟩, step131841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33655 : Forces 13 101 9 [1,3,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72580⟩, step72581⟩, step72582⟩, True.intro⟩, step72583⟩, step72584⟩, step72585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33656 : Forces 13 101 9 [1,3,0,0,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33657 : Forces 13 101 9 [1,3,8,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x154c84206962108)] ?_
  decide +kernel

end Pure13L101
