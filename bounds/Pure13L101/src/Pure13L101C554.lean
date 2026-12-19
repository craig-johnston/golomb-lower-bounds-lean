import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116232 : Forces 13 101 11 [1,3,0,0,9,6,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step185108 : Forces 13 101 12 [1,3,10,0,9,6,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step185109 : Forces 13 101 12 [1,3,10,11,9,6,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185110 : Forces 13 101 12 [1,3,10,0,9,6,11,8,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step273185 : Forces 13 101 13 [1,3,10,0,9,6,0,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step273186 : Forces 13 101 13 [1,3,10,12,9,6,0,8,11,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step273187 : Forces 13 101 13 [1,3,10,0,9,6,12,8,11,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step273188 : Forces 13 101 13 [1,3,10,0,9,6,0,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185111 : Forces 13 101 12 [1,3,10,0,9,6,0,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273186⟩, True.intro⟩, True.intro⟩, step273187⟩, True.intro⟩, True.intro⟩, step273188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185112 : Forces 13 101 12 [1,3,10,0,9,6,0,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116233 : Forces 13 101 11 [1,3,10,0,9,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185109⟩, True.intro⟩, True.intro⟩, step185110⟩, True.intro⟩, step185111⟩, step185112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185113 : Forces 13 101 12 [1,3,0,10,9,6,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185114 : Forces 13 101 12 [1,3,11,10,9,6,0,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step185115 : Forces 13 101 12 [1,3,0,10,9,6,11,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step185116 : Forces 13 101 12 [1,3,0,10,9,6,0,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273189 : Forces 13 101 13 [1,3,0,10,9,6,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step273190 : Forces 13 101 13 [1,3,12,10,9,6,0,8,0,11,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273191 : Forces 13 101 13 [1,3,0,10,9,6,12,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step273192 : Forces 13 101 13 [1,3,0,10,9,6,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step185117 : Forces 13 101 12 [1,3,0,10,9,6,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273191⟩, True.intro⟩, step273192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116234 : Forces 13 101 11 [1,3,0,10,9,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185115⟩, True.intro⟩, step185116⟩, step185117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185118 : Forces 13 101 12 [1,3,0,0,9,6,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185119 : Forces 13 101 12 [1,3,11,0,9,6,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step273193 : Forces 13 101 13 [1,3,0,11,9,6,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273194 : Forces 13 101 13 [1,3,12,11,9,6,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273195 : Forces 13 101 13 [1,3,0,11,9,6,10,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step360188 : Forces 13 101 14 [1,3,0,11,9,6,10,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360189 : Forces 13 101 14 [1,3,13,11,9,6,10,8,0,12,2,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step360190 : Forces 13 101 14 [1,3,0,11,9,6,10,8,13,12,2,5] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step273196 : Forces 13 101 13 [1,3,0,11,9,6,10,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step360188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185120 : Forces 13 101 12 [1,3,0,11,9,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273195⟩, step273196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273197 : Forces 13 101 13 [1,3,0,0,9,6,10,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273198 : Forces 13 101 13 [1,3,12,0,9,6,10,8,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step360191 : Forces 13 101 14 [1,3,0,12,9,6,10,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360192 : Forces 13 101 14 [1,3,13,12,9,6,10,8,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step360193 : Forces 13 101 14 [1,3,0,12,9,6,10,8,11,13,2,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step273199 : Forces 13 101 13 [1,3,0,12,9,6,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step360191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273200 : Forces 13 101 13 [1,3,0,0,9,6,10,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185121 : Forces 13 101 12 [1,3,0,0,9,6,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273198⟩, step273199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185122 : Forces 13 101 12 [1,3,0,0,9,6,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116235 : Forces 13 101 11 [1,3,0,0,9,6,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185119⟩, step185120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185121⟩, step185122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185123 : Forces 13 101 12 [1,3,0,0,9,6,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185124 : Forces 13 101 12 [1,3,11,0,9,6,0,8,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step273201 : Forces 13 101 13 [1,3,0,11,9,6,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273202 : Forces 13 101 13 [1,3,12,11,9,6,0,8,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step273203 : Forces 13 101 13 [1,3,0,11,9,6,12,8,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step360194 : Forces 13 101 14 [1,3,0,11,9,6,0,8,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step360195 : Forces 13 101 14 [1,3,13,11,9,6,0,8,10,12,2,5] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step360196 : Forces 13 101 14 [1,3,0,11,9,6,13,8,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step273204 : Forces 13 101 13 [1,3,0,11,9,6,0,8,10,12,2,5] [] Required := by
  refine splitGap ?_ step360194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185125 : Forces 13 101 12 [1,3,0,11,9,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273203⟩, True.intro⟩, True.intro⟩, step273204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273205 : Forces 13 101 13 [1,3,0,0,9,6,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273206 : Forces 13 101 13 [1,3,12,0,9,6,11,8,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step360197 : Forces 13 101 14 [1,3,0,12,9,6,11,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360198 : Forces 13 101 14 [1,3,13,12,9,6,11,8,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step360199 : Forces 13 101 14 [1,3,0,12,9,6,11,8,10,13,2,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step273207 : Forces 13 101 13 [1,3,0,12,9,6,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step360197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273208 : Forces 13 101 13 [1,3,0,0,9,6,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step185126 : Forces 13 101 12 [1,3,0,0,9,6,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273206⟩, step273207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185127 : Forces 13 101 12 [1,3,0,0,9,6,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116236 : Forces 13 101 11 [1,3,0,0,9,6,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185124⟩, step185125⟩, True.intro⟩, True.intro⟩, step185126⟩, True.intro⟩, True.intro⟩, step185127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185128 : Forces 13 101 12 [1,3,0,0,9,6,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step185129 : Forces 13 101 12 [1,3,11,0,9,6,0,8,0,10,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step360200 : Forces 13 101 14 [1,3,0,11,9,6,0,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360201 : Forces 13 101 14 [1,3,13,11,9,6,0,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409559 : Forces 13 101 15 [1,3,0,11,9,6,13,8,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409560 : Forces 13 101 15 [1,3,14,11,9,6,13,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409561 : Forces 13 101 15 [1,3,0,11,9,6,13,8,14,10,2,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step360202 : Forces 13 101 14 [1,3,0,11,9,6,13,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step409559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409562 : Forces 13 101 15 [1,3,0,11,9,6,0,8,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step409563 : Forces 13 101 15 [1,3,14,11,9,6,0,8,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409564 : Forces 13 101 15 [1,3,0,11,9,6,14,8,13,10,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step360203 : Forces 13 101 14 [1,3,0,11,9,6,0,8,13,10,2,5] [] Required := by
  refine splitGap ?_ step409562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273209 : Forces 13 101 13 [1,3,0,11,9,6,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step360200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360202⟩, True.intro⟩, step360203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185130 : Forces 13 101 12 [1,3,0,11,9,6,0,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273209
  decide +kernel

theorem step185131 : Forces 13 101 12 [1,3,0,0,9,6,11,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step360204 : Forces 13 101 14 [1,3,0,0,9,6,0,8,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step360205 : Forces 13 101 14 [1,3,13,0,9,6,0,8,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360206 : Forces 13 101 14 [1,3,0,13,9,6,0,8,11,10,2,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step360207 : Forces 13 101 14 [1,3,0,0,9,6,13,8,11,10,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step273210 : Forces 13 101 13 [1,3,0,0,9,6,0,8,11,10,2,5] [] Required := by
  refine splitGap ?_ step360204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360205⟩, step360206⟩, True.intro⟩, True.intro⟩, step360207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185132 : Forces 13 101 12 [1,3,0,0,9,6,0,8,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273210
  decide +kernel

theorem step116237 : Forces 13 101 11 [1,3,0,0,9,6,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step185128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185129⟩, step185130⟩, True.intro⟩, True.intro⟩, step185131⟩, True.intro⟩, step185132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62834 : Forces 13 101 10 [1,3,0,0,9,6,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116233⟩, step116234⟩, True.intro⟩, True.intro⟩, step116235⟩, True.intro⟩, step116236⟩, step116237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116238 : Forces 13 101 11 [1,3,0,0,0,6,9,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step116239 : Forces 13 101 11 [1,3,10,0,0,6,9,8,0,0,2,5] [] Required := by
  refine priced 10001 [(833,p 0xcae4a5025271e58841842082102),(834,p 0xca64a5025271e58841842082102),(1666,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step185133 : Forces 13 101 12 [1,3,0,10,0,6,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185134 : Forces 13 101 12 [1,3,11,10,0,6,9,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step185135 : Forces 13 101 12 [1,3,0,10,11,6,9,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step273211 : Forces 13 101 13 [1,3,0,10,0,6,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273212 : Forces 13 101 13 [1,3,12,10,0,6,9,8,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273213 : Forces 13 101 13 [1,3,0,10,12,6,9,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273214 : Forces 13 101 13 [1,3,0,10,0,6,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185136 : Forces 13 101 12 [1,3,0,10,0,6,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273212⟩, True.intro⟩, step273213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273215 : Forces 13 101 13 [1,3,0,10,0,6,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273216 : Forces 13 101 13 [1,3,12,10,0,6,9,8,0,11,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273217 : Forces 13 101 13 [1,3,0,10,12,6,9,8,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step273218 : Forces 13 101 13 [1,3,0,10,0,6,9,8,12,11,2,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step185137 : Forces 13 101 12 [1,3,0,10,0,6,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273216⟩, True.intro⟩, step273217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116240 : Forces 13 101 11 [1,3,0,10,0,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185134⟩, True.intro⟩, step185135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185136⟩, step185137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185138 : Forces 13 101 12 [1,3,0,0,10,6,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185139 : Forces 13 101 12 [1,3,11,0,10,6,9,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273219 : Forces 13 101 13 [1,3,0,11,10,6,9,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273220 : Forces 13 101 13 [1,3,12,11,10,6,9,8,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step360208 : Forces 13 101 14 [1,3,0,11,10,6,9,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360209 : Forces 13 101 14 [1,3,13,11,10,6,9,8,12,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360210 : Forces 13 101 14 [1,3,0,11,10,6,9,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step273221 : Forces 13 101 13 [1,3,0,11,10,6,9,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step360208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360211 : Forces 13 101 14 [1,3,0,11,10,6,9,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360212 : Forces 13 101 14 [1,3,13,11,10,6,9,8,0,12,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360213 : Forces 13 101 14 [1,3,0,11,10,6,9,8,13,12,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step273222 : Forces 13 101 13 [1,3,0,11,10,6,9,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step360211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185140 : Forces 13 101 12 [1,3,0,11,10,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step273219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273221⟩, step273222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273223 : Forces 13 101 13 [1,3,0,0,10,6,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273224 : Forces 13 101 13 [1,3,12,0,10,6,9,8,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273225 : Forces 13 101 13 [1,3,0,12,10,6,9,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273226 : Forces 13 101 13 [1,3,0,0,10,6,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185141 : Forces 13 101 12 [1,3,0,0,10,6,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step273223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273224⟩, step273225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273227 : Forces 13 101 13 [1,3,0,0,10,6,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step273228 : Forces 13 101 13 [1,3,12,0,10,6,9,8,0,11,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step409565 : Forces 13 101 15 [1,3,0,12,10,6,9,8,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409566 : Forces 13 101 15 [1,3,14,12,10,6,9,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409567 : Forces 13 101 15 [1,3,0,12,10,6,9,8,14,11,2,5] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step360214 : Forces 13 101 14 [1,3,0,12,10,6,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step409565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273229 : Forces 13 101 13 [1,3,0,12,10,6,9,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360214
  decide +kernel

theorem step273230 : Forces 13 101 13 [1,3,0,0,10,6,9,8,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step185142 : Forces 13 101 12 [1,3,0,0,10,6,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step273227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273228⟩, step273229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116241 : Forces 13 101 11 [1,3,0,0,10,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step185138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185139⟩, step185140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185141⟩, step185142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185143 : Forces 13 101 12 [1,3,0,0,0,6,9,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185144 : Forces 13 101 12 [1,3,11,0,0,6,9,8,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273231 : Forces 13 101 13 [1,3,0,11,0,6,9,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273232 : Forces 13 101 13 [1,3,12,11,0,6,9,8,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step273233 : Forces 13 101 13 [1,3,0,11,12,6,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step273234 : Forces 13 101 13 [1,3,0,11,0,6,9,8,10,12,2,5] [] Required := by
  refine priced 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(666,p 0x162948)] ?_
  decide +kernel

theorem step185145 : Forces 13 101 12 [1,3,0,11,0,6,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step273231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273232⟩, True.intro⟩, step273233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185146 : Forces 13 101 12 [1,3,0,0,11,6,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185147 : Forces 13 101 12 [1,3,0,0,0,6,9,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116242 : Forces 13 101 11 [1,3,0,0,0,6,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step185143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185144⟩, step185145⟩, step185146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116243 : Forces 13 101 11 [1,3,0,0,0,6,9,8,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62835 : Forces 13 101 10 [1,3,0,0,0,6,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116239⟩, step116240⟩, step116241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116242⟩, step116243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116244 : Forces 13 101 11 [1,3,0,0,0,6,0,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step185148 : Forces 13 101 12 [1,3,10,0,0,6,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step273235 : Forces 13 101 13 [1,3,10,11,0,6,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step434605 : Forces 13 101 16 [1,3,10,11,12,6,0,8,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step434606 : Forces 13 101 16 [1,3,10,11,12,6,15,8,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step434607 : Forces 13 101 16 [1,3,10,11,12,6,0,8,9,15,2,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409568 : Forces 13 101 15 [1,3,10,11,12,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step434605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434606⟩, True.intro⟩, True.intro⟩, step434607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360215 : Forces 13 101 14 [1,3,10,11,12,6,0,8,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409568
  decide +kernel

theorem step273236 : Forces 13 101 13 [1,3,10,11,12,6,0,8,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360215
  decide +kernel

theorem step434608 : Forces 13 101 16 [1,3,10,11,0,6,12,8,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step434609 : Forces 13 101 16 [1,3,10,11,15,6,12,8,9,0,2,5] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step434610 : Forces 13 101 16 [1,3,10,11,0,6,12,8,9,15,2,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409569 : Forces 13 101 15 [1,3,10,11,0,6,12,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step434608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360216 : Forces 13 101 14 [1,3,10,11,0,6,12,8,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409569
  decide +kernel

theorem step273237 : Forces 13 101 13 [1,3,10,11,0,6,12,8,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360216
  decide +kernel

theorem step273238 : Forces 13 101 13 [1,3,10,11,0,6,0,8,9,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185149 : Forces 13 101 12 [1,3,10,11,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273236⟩, True.intro⟩, step273237⟩, True.intro⟩, True.intro⟩, step273238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185150 : Forces 13 101 12 [1,3,10,0,11,6,0,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185151 : Forces 13 101 12 [1,3,10,0,0,6,11,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185152 : Forces 13 101 12 [1,3,10,0,0,6,0,8,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116245 : Forces 13 101 11 [1,3,10,0,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185149⟩, step185150⟩, True.intro⟩, step185151⟩, True.intro⟩, True.intro⟩, step185152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185153 : Forces 13 101 12 [1,3,0,10,0,6,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273239 : Forces 13 101 13 [1,3,11,10,0,6,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step273240 : Forces 13 101 13 [1,3,11,10,12,6,0,8,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step360217 : Forces 13 101 14 [1,3,11,10,0,6,12,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step360218 : Forces 13 101 14 [1,3,11,10,13,6,12,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360219 : Forces 13 101 14 [1,3,11,10,0,6,12,8,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step273241 : Forces 13 101 13 [1,3,11,10,0,6,12,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step360217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273242 : Forces 13 101 13 [1,3,11,10,0,6,0,8,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185154 : Forces 13 101 12 [1,3,11,10,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273240⟩, True.intro⟩, step273241⟩, True.intro⟩, True.intro⟩, step273242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185155 : Forces 13 101 12 [1,3,0,10,11,6,0,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185156 : Forces 13 101 12 [1,3,0,10,0,6,11,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185157 : Forces 13 101 12 [1,3,0,10,0,6,0,8,9,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116246 : Forces 13 101 11 [1,3,0,10,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185154⟩, True.intro⟩, step185155⟩, True.intro⟩, step185156⟩, True.intro⟩, True.intro⟩, step185157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185158 : Forces 13 101 12 [1,3,0,0,10,6,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step273243 : Forces 13 101 13 [1,3,11,0,10,6,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step273244 : Forces 13 101 13 [1,3,11,12,10,6,0,8,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step360220 : Forces 13 101 14 [1,3,11,0,10,6,12,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360221 : Forces 13 101 14 [1,3,11,13,10,6,12,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360222 : Forces 13 101 14 [1,3,11,0,10,6,12,8,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step273245 : Forces 13 101 13 [1,3,11,0,10,6,12,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step360220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273246 : Forces 13 101 13 [1,3,11,0,10,6,0,8,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185159 : Forces 13 101 12 [1,3,11,0,10,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273244⟩, True.intro⟩, True.intro⟩, step273245⟩, True.intro⟩, True.intro⟩, step273246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273247 : Forces 13 101 13 [1,3,0,11,10,6,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273248 : Forces 13 101 13 [1,3,12,11,10,6,0,8,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step360223 : Forces 13 101 14 [1,3,0,11,10,6,12,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360224 : Forces 13 101 14 [1,3,13,11,10,6,12,8,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360225 : Forces 13 101 14 [1,3,0,11,10,6,12,8,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step273249 : Forces 13 101 13 [1,3,0,11,10,6,12,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step360223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273250 : Forces 13 101 13 [1,3,0,11,10,6,0,8,9,12,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185160 : Forces 13 101 12 [1,3,0,11,10,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273249⟩, True.intro⟩, True.intro⟩, step273250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185161 : Forces 13 101 12 [1,3,0,0,10,6,11,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185162 : Forces 13 101 12 [1,3,0,0,10,6,0,8,9,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step116247 : Forces 13 101 11 [1,3,0,0,10,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185159⟩, step185160⟩, True.intro⟩, True.intro⟩, step185161⟩, True.intro⟩, True.intro⟩, step185162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185163 : Forces 13 101 12 [1,3,0,0,0,6,10,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step273251 : Forces 13 101 13 [1,3,11,0,0,6,10,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step273252 : Forces 13 101 13 [1,3,11,12,0,6,10,8,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step273253 : Forces 13 101 13 [1,3,11,0,12,6,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273254 : Forces 13 101 13 [1,3,11,0,0,6,10,8,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185164 : Forces 13 101 12 [1,3,11,0,0,6,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273252⟩, step273253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273255 : Forces 13 101 13 [1,3,0,11,0,6,10,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273256 : Forces 13 101 13 [1,3,12,11,0,6,10,8,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step273257 : Forces 13 101 13 [1,3,0,11,12,6,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273258 : Forces 13 101 13 [1,3,0,11,0,6,10,8,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step185165 : Forces 13 101 12 [1,3,0,11,0,6,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step273255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273256⟩, True.intro⟩, step273257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185166 : Forces 13 101 12 [1,3,0,0,11,6,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185167 : Forces 13 101 12 [1,3,0,0,0,6,10,8,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116248 : Forces 13 101 11 [1,3,0,0,0,6,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step185163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185164⟩, step185165⟩, step185166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116249 : Forces 13 101 11 [1,3,0,0,0,6,0,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62836 : Forces 13 101 10 [1,3,0,0,0,6,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step116244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116245⟩, step116246⟩, step116247⟩, True.intro⟩, step116248⟩, True.intro⟩, True.intro⟩, step116249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116250 : Forces 13 101 11 [1,3,0,0,0,6,0,8,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116251 : Forces 13 101 11 [1,3,10,0,0,6,0,8,0,9,2,5] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step273259 : Forces 13 101 13 [1,3,0,10,0,6,0,8,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273260 : Forces 13 101 13 [1,3,12,10,0,6,0,8,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360226 : Forces 13 101 14 [1,3,0,10,12,6,0,8,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360227 : Forces 13 101 14 [1,3,13,10,12,6,0,8,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409570 : Forces 13 101 15 [1,3,0,10,12,6,13,8,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409571 : Forces 13 101 15 [1,3,14,10,12,6,13,8,0,9,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step409572 : Forces 13 101 15 [1,3,0,10,12,6,13,8,14,9,2,5] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step360228 : Forces 13 101 14 [1,3,0,10,12,6,13,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step409570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360229 : Forces 13 101 14 [1,3,0,10,12,6,0,8,13,9,2,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step273261 : Forces 13 101 13 [1,3,0,10,12,6,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step360226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360228⟩, True.intro⟩, step360229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360230 : Forces 13 101 14 [1,3,0,10,0,6,12,8,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360231 : Forces 13 101 14 [1,3,13,10,0,6,12,8,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409573 : Forces 13 101 15 [1,3,0,10,13,6,12,8,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409574 : Forces 13 101 15 [1,3,14,10,13,6,12,8,0,9,2,5] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step409575 : Forces 13 101 15 [1,3,0,10,13,6,12,8,14,9,2,5] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step360232 : Forces 13 101 14 [1,3,0,10,13,6,12,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step409573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360233 : Forces 13 101 14 [1,3,0,10,0,6,12,8,13,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step273262 : Forces 13 101 13 [1,3,0,10,0,6,12,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step360230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360231⟩, True.intro⟩, step360232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273263 : Forces 13 101 13 [1,3,0,10,0,6,0,8,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step185168 : Forces 13 101 12 [1,3,0,10,0,6,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step273259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273260⟩, True.intro⟩, step273261⟩, True.intro⟩, step273262⟩, True.intro⟩, step273263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116252 : Forces 13 101 11 [1,3,0,10,0,6,0,8,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185168
  decide +kernel

theorem step116253 : Forces 13 101 11 [1,3,0,0,10,6,0,8,0,9,2,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step116254 : Forces 13 101 11 [1,3,0,0,0,6,10,8,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step116255 : Forces 13 101 11 [1,3,0,0,0,6,0,8,10,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step62837 : Forces 13 101 10 [1,3,0,0,0,6,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step116250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116251⟩, step116252⟩, step116253⟩, True.intro⟩, step116254⟩, True.intro⟩, step116255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
