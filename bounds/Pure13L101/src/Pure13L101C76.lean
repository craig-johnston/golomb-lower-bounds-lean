import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22942 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22943 : Forces 13 101 9 [1,2,8,0,0,7,0,6,0,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x32a92941120e61a58841842082102),(1428,p 0x2e992940f1ce61a2108),(1429,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step102050 : Forces 13 101 11 [1,2,0,8,0,7,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102051 : Forces 13 101 11 [1,2,10,8,0,7,0,6,0,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step167962 : Forces 13 101 12 [1,2,0,8,10,7,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167963 : Forces 13 101 12 [1,2,11,8,10,7,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step167964 : Forces 13 101 12 [1,2,0,8,10,7,11,6,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167965 : Forces 13 101 12 [1,2,0,8,10,7,0,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step255218 : Forces 13 101 13 [1,2,0,8,10,7,0,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step255219 : Forces 13 101 13 [1,2,12,8,10,7,0,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step255220 : Forces 13 101 13 [1,2,0,8,10,7,12,6,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255221 : Forces 13 101 13 [1,2,0,8,10,7,0,6,12,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167966 : Forces 13 101 12 [1,2,0,8,10,7,0,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255220⟩, True.intro⟩, step255221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102052 : Forces 13 101 11 [1,2,0,8,10,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167964⟩, True.intro⟩, step167965⟩, step167966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167967 : Forces 13 101 12 [1,2,0,8,0,7,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167968 : Forces 13 101 12 [1,2,11,8,0,7,10,6,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step255222 : Forces 13 101 13 [1,2,0,8,11,7,10,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255223 : Forces 13 101 13 [1,2,12,8,11,7,10,6,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step255224 : Forces 13 101 13 [1,2,0,8,11,7,10,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255225 : Forces 13 101 13 [1,2,0,8,11,7,10,6,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167969 : Forces 13 101 12 [1,2,0,8,11,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255224⟩, step255225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167970 : Forces 13 101 12 [1,2,0,8,0,7,10,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step255226 : Forces 13 101 13 [1,2,0,8,0,7,10,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255227 : Forces 13 101 13 [1,2,12,8,0,7,10,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step255228 : Forces 13 101 13 [1,2,0,8,12,7,10,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step255229 : Forces 13 101 13 [1,2,0,8,0,7,10,6,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167971 : Forces 13 101 12 [1,2,0,8,0,7,10,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255227⟩, True.intro⟩, step255228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102053 : Forces 13 101 11 [1,2,0,8,0,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167968⟩, True.intro⟩, step167969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167970⟩, step167971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167972 : Forces 13 101 12 [1,2,0,8,0,7,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167973 : Forces 13 101 12 [1,2,11,8,0,7,0,6,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step255230 : Forces 13 101 13 [1,2,0,8,11,7,0,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255231 : Forces 13 101 13 [1,2,12,8,11,7,0,6,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step255232 : Forces 13 101 13 [1,2,0,8,11,7,12,6,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255233 : Forces 13 101 13 [1,2,0,8,11,7,0,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167974 : Forces 13 101 12 [1,2,0,8,11,7,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255232⟩, True.intro⟩, True.intro⟩, step255233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255234 : Forces 13 101 13 [1,2,0,8,0,7,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255235 : Forces 13 101 13 [1,2,12,8,0,7,11,6,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step255236 : Forces 13 101 13 [1,2,0,8,12,7,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255237 : Forces 13 101 13 [1,2,0,8,0,7,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167975 : Forces 13 101 12 [1,2,0,8,0,7,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255235⟩, True.intro⟩, step255236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167976 : Forces 13 101 12 [1,2,0,8,0,7,0,6,10,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102054 : Forces 13 101 11 [1,2,0,8,0,7,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step167972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167973⟩, True.intro⟩, step167974⟩, True.intro⟩, step167975⟩, True.intro⟩, True.intro⟩, step167976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167977 : Forces 13 101 12 [1,2,0,8,0,7,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167978 : Forces 13 101 12 [1,2,11,8,0,7,0,6,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step167979 : Forces 13 101 12 [1,2,0,8,11,7,0,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step255238 : Forces 13 101 13 [1,2,0,8,0,7,11,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255239 : Forces 13 101 13 [1,2,12,8,0,7,11,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step255240 : Forces 13 101 13 [1,2,0,8,12,7,11,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step255241 : Forces 13 101 13 [1,2,0,8,0,7,11,6,12,10,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step167980 : Forces 13 101 12 [1,2,0,8,0,7,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255239⟩, True.intro⟩, step255240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167981 : Forces 13 101 12 [1,2,0,8,0,7,0,6,11,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102055 : Forces 13 101 11 [1,2,0,8,0,7,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step167977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167978⟩, True.intro⟩, step167979⟩, True.intro⟩, step167980⟩, True.intro⟩, step167981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51340 : Forces 13 101 10 [1,2,0,8,0,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102051⟩, True.intro⟩, step102052⟩, True.intro⟩, step102053⟩, True.intro⟩, step102054⟩, step102055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22944 : Forces 13 101 9 [1,2,0,8,0,7,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51340
  decide +kernel

theorem step102056 : Forces 13 101 11 [1,2,0,0,8,7,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102057 : Forces 13 101 11 [1,2,10,0,8,7,0,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step167982 : Forces 13 101 12 [1,2,0,10,8,7,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167983 : Forces 13 101 12 [1,2,11,10,8,7,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step167984 : Forces 13 101 12 [1,2,0,10,8,7,11,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255242 : Forces 13 101 13 [1,2,0,10,8,7,0,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255243 : Forces 13 101 13 [1,2,12,10,8,7,0,6,11,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255244 : Forces 13 101 13 [1,2,0,10,8,7,12,6,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step349969 : Forces 13 101 14 [1,2,0,10,8,7,0,6,11,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349970 : Forces 13 101 14 [1,2,13,10,8,7,0,6,11,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349971 : Forces 13 101 14 [1,2,0,10,8,7,13,6,11,12,4,5] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step255245 : Forces 13 101 13 [1,2,0,10,8,7,0,6,11,12,4,5] [] Required := by
  refine splitGap ?_ step349969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167985 : Forces 13 101 12 [1,2,0,10,8,7,0,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255244⟩, True.intro⟩, True.intro⟩, step255245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167986 : Forces 13 101 12 [1,2,0,10,8,7,0,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102058 : Forces 13 101 11 [1,2,0,10,8,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167984⟩, True.intro⟩, step167985⟩, step167986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167987 : Forces 13 101 12 [1,2,0,0,8,7,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167988 : Forces 13 101 12 [1,2,11,0,8,7,10,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step255246 : Forces 13 101 13 [1,2,0,11,8,7,10,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255247 : Forces 13 101 13 [1,2,12,11,8,7,10,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step255248 : Forces 13 101 13 [1,2,0,11,8,7,10,6,12,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255249 : Forces 13 101 13 [1,2,0,11,8,7,10,6,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167989 : Forces 13 101 12 [1,2,0,11,8,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255248⟩, step255249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167990 : Forces 13 101 12 [1,2,0,0,8,7,10,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167991 : Forces 13 101 12 [1,2,0,0,8,7,10,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102059 : Forces 13 101 11 [1,2,0,0,8,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167988⟩, step167989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167990⟩, step167991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167992 : Forces 13 101 12 [1,2,0,0,8,7,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167993 : Forces 13 101 12 [1,2,11,0,8,7,0,6,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step255250 : Forces 13 101 13 [1,2,0,11,8,7,0,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255251 : Forces 13 101 13 [1,2,12,11,8,7,0,6,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255252 : Forces 13 101 13 [1,2,0,11,8,7,12,6,10,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255253 : Forces 13 101 13 [1,2,0,11,8,7,0,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167994 : Forces 13 101 12 [1,2,0,11,8,7,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255252⟩, True.intro⟩, True.intro⟩, step255253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255254 : Forces 13 101 13 [1,2,0,0,8,7,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255255 : Forces 13 101 13 [1,2,12,0,8,7,11,6,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255256 : Forces 13 101 13 [1,2,0,12,8,7,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255257 : Forces 13 101 13 [1,2,0,0,8,7,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167995 : Forces 13 101 12 [1,2,0,0,8,7,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255255⟩, step255256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167996 : Forces 13 101 12 [1,2,0,0,8,7,0,6,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102060 : Forces 13 101 11 [1,2,0,0,8,7,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step167992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167993⟩, step167994⟩, True.intro⟩, True.intro⟩, step167995⟩, True.intro⟩, True.intro⟩, step167996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167997 : Forces 13 101 12 [1,2,0,0,8,7,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step167998 : Forces 13 101 12 [1,2,11,0,8,7,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167999 : Forces 13 101 12 [1,2,0,11,8,7,0,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step255258 : Forces 13 101 13 [1,2,0,0,8,7,11,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step255259 : Forces 13 101 13 [1,2,12,0,8,7,11,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step349972 : Forces 13 101 14 [1,2,0,12,8,7,11,6,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349973 : Forces 13 101 14 [1,2,13,12,8,7,11,6,0,10,4,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step349974 : Forces 13 101 14 [1,2,0,12,8,7,11,6,13,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step255260 : Forces 13 101 13 [1,2,0,12,8,7,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step349972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255261 : Forces 13 101 13 [1,2,0,0,8,7,11,6,12,10,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step168000 : Forces 13 101 12 [1,2,0,0,8,7,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255259⟩, step255260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255262 : Forces 13 101 13 [1,2,0,0,8,7,0,6,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step255263 : Forces 13 101 13 [1,2,12,0,8,7,0,6,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step255264 : Forces 13 101 13 [1,2,0,12,8,7,0,6,11,10,4,5] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step255265 : Forces 13 101 13 [1,2,0,0,8,7,12,6,11,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step168001 : Forces 13 101 12 [1,2,0,0,8,7,0,6,11,10,4,5] [] Required := by
  refine splitGap ?_ step255262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255263⟩, step255264⟩, True.intro⟩, True.intro⟩, step255265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102061 : Forces 13 101 11 [1,2,0,0,8,7,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step167997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167998⟩, step167999⟩, True.intro⟩, True.intro⟩, step168000⟩, True.intro⟩, step168001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51341 : Forces 13 101 10 [1,2,0,0,8,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102057⟩, step102058⟩, True.intro⟩, True.intro⟩, step102059⟩, True.intro⟩, step102060⟩, step102061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22945 : Forces 13 101 9 [1,2,0,0,8,7,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51341
  decide +kernel

theorem step102062 : Forces 13 101 11 [1,2,0,0,0,7,8,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step102063 : Forces 13 101 11 [1,2,10,0,0,7,8,6,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x1725291a2108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step168002 : Forces 13 101 12 [1,2,0,10,0,7,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168003 : Forces 13 101 12 [1,2,11,10,0,7,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step168004 : Forces 13 101 12 [1,2,0,10,11,7,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step255266 : Forces 13 101 13 [1,2,0,10,0,7,8,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255267 : Forces 13 101 13 [1,2,12,10,0,7,8,6,11,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step349975 : Forces 13 101 14 [1,2,0,10,12,7,8,6,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349976 : Forces 13 101 14 [1,2,13,10,12,7,8,6,11,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step349977 : Forces 13 101 14 [1,2,0,10,12,7,8,6,11,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255268 : Forces 13 101 13 [1,2,0,10,12,7,8,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step349975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255269 : Forces 13 101 13 [1,2,0,10,0,7,8,6,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168005 : Forces 13 101 12 [1,2,0,10,0,7,8,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255267⟩, True.intro⟩, step255268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168006 : Forces 13 101 12 [1,2,0,10,0,7,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102064 : Forces 13 101 11 [1,2,0,10,0,7,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168003⟩, True.intro⟩, step168004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168005⟩, step168006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168007 : Forces 13 101 12 [1,2,0,0,10,7,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step168008 : Forces 13 101 12 [1,2,11,0,10,7,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step168009 : Forces 13 101 12 [1,2,0,11,10,7,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step168010 : Forces 13 101 12 [1,2,0,0,10,7,8,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168011 : Forces 13 101 12 [1,2,0,0,10,7,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102065 : Forces 13 101 11 [1,2,0,0,10,7,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step168007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168008⟩, step168009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168010⟩, step168011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168012 : Forces 13 101 12 [1,2,0,0,0,7,8,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168013 : Forces 13 101 12 [1,2,11,0,0,7,8,6,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step255270 : Forces 13 101 13 [1,2,0,11,0,7,8,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255271 : Forces 13 101 13 [1,2,12,11,0,7,8,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349978 : Forces 13 101 14 [1,2,0,11,12,7,8,6,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349979 : Forces 13 101 14 [1,2,13,11,12,7,8,6,10,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step349980 : Forces 13 101 14 [1,2,0,11,12,7,8,6,10,13,4,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step255272 : Forces 13 101 13 [1,2,0,11,12,7,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step349978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255273 : Forces 13 101 13 [1,2,0,11,0,7,8,6,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168014 : Forces 13 101 12 [1,2,0,11,0,7,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255271⟩, True.intro⟩, step255272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255274 : Forces 13 101 13 [1,2,0,0,11,7,8,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255275 : Forces 13 101 13 [1,2,12,0,11,7,8,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349981 : Forces 13 101 14 [1,2,0,12,11,7,8,6,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349982 : Forces 13 101 14 [1,2,13,12,11,7,8,6,10,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step349983 : Forces 13 101 14 [1,2,0,12,11,7,8,6,10,13,4,5] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step255276 : Forces 13 101 13 [1,2,0,12,11,7,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step349981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255277 : Forces 13 101 13 [1,2,0,0,11,7,8,6,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step168015 : Forces 13 101 12 [1,2,0,0,11,7,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255275⟩, step255276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168016 : Forces 13 101 12 [1,2,0,0,0,7,8,6,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102066 : Forces 13 101 11 [1,2,0,0,0,7,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step168012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168013⟩, step168014⟩, step168015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102067 : Forces 13 101 11 [1,2,0,0,0,7,8,6,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51342 : Forces 13 101 10 [1,2,0,0,0,7,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102063⟩, step102064⟩, step102065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102066⟩, step102067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22946 : Forces 13 101 9 [1,2,0,0,0,7,8,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51342
  decide +kernel

theorem step102068 : Forces 13 101 11 [1,2,0,0,0,7,0,6,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102069 : Forces 13 101 11 [1,2,10,0,0,7,0,6,8,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x5a941ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step168017 : Forces 13 101 12 [1,2,0,10,0,7,0,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168018 : Forces 13 101 12 [1,2,11,10,0,7,0,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255278 : Forces 13 101 13 [1,2,0,10,11,7,0,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255279 : Forces 13 101 13 [1,2,12,10,11,7,0,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255280 : Forces 13 101 13 [1,2,0,10,11,7,12,6,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255281 : Forces 13 101 13 [1,2,0,10,11,7,0,6,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168019 : Forces 13 101 12 [1,2,0,10,11,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255280⟩, True.intro⟩, True.intro⟩, step255281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255282 : Forces 13 101 13 [1,2,0,10,0,7,11,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255283 : Forces 13 101 13 [1,2,12,10,0,7,11,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step349984 : Forces 13 101 14 [1,2,0,10,12,7,11,6,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349985 : Forces 13 101 14 [1,2,13,10,12,7,11,6,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step349986 : Forces 13 101 14 [1,2,0,10,12,7,11,6,8,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255284 : Forces 13 101 13 [1,2,0,10,12,7,11,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step349984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255285 : Forces 13 101 13 [1,2,0,10,0,7,11,6,8,12,4,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step168020 : Forces 13 101 12 [1,2,0,10,0,7,11,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255283⟩, True.intro⟩, step255284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168021 : Forces 13 101 12 [1,2,0,10,0,7,0,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102070 : Forces 13 101 11 [1,2,0,10,0,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step168017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168018⟩, True.intro⟩, step168019⟩, True.intro⟩, step168020⟩, True.intro⟩, True.intro⟩, step168021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168022 : Forces 13 101 12 [1,2,0,0,10,7,0,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168023 : Forces 13 101 12 [1,2,11,0,10,7,0,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255286 : Forces 13 101 13 [1,2,0,11,10,7,0,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255287 : Forces 13 101 13 [1,2,12,11,10,7,0,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255288 : Forces 13 101 13 [1,2,0,11,10,7,12,6,8,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255289 : Forces 13 101 13 [1,2,0,11,10,7,0,6,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168024 : Forces 13 101 12 [1,2,0,11,10,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255288⟩, True.intro⟩, True.intro⟩, step255289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168025 : Forces 13 101 12 [1,2,0,0,10,7,11,6,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step168026 : Forces 13 101 12 [1,2,0,0,10,7,0,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step102071 : Forces 13 101 11 [1,2,0,0,10,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step168022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168023⟩, step168024⟩, True.intro⟩, True.intro⟩, step168025⟩, True.intro⟩, True.intro⟩, step168026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168027 : Forces 13 101 12 [1,2,0,0,0,7,10,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168028 : Forces 13 101 12 [1,2,11,0,0,7,10,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255290 : Forces 13 101 13 [1,2,0,11,0,7,10,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255291 : Forces 13 101 13 [1,2,12,11,0,7,10,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255292 : Forces 13 101 13 [1,2,0,11,12,7,10,6,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step255293 : Forces 13 101 13 [1,2,0,11,0,7,10,6,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step168029 : Forces 13 101 12 [1,2,0,11,0,7,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255291⟩, True.intro⟩, step255292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255294 : Forces 13 101 13 [1,2,0,0,11,7,10,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255295 : Forces 13 101 13 [1,2,12,0,11,7,10,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255296 : Forces 13 101 13 [1,2,0,12,11,7,10,6,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step255297 : Forces 13 101 13 [1,2,0,0,11,7,10,6,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step168030 : Forces 13 101 12 [1,2,0,0,11,7,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255295⟩, step255296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168031 : Forces 13 101 12 [1,2,0,0,0,7,10,6,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step102072 : Forces 13 101 11 [1,2,0,0,0,7,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step168027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168028⟩, step168029⟩, step168030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102073 : Forces 13 101 11 [1,2,0,0,0,7,0,6,8,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51343 : Forces 13 101 10 [1,2,0,0,0,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step102068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102069⟩, step102070⟩, step102071⟩, True.intro⟩, step102072⟩, True.intro⟩, True.intro⟩, step102073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22947 : Forces 13 101 9 [1,2,0,0,0,7,0,6,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51343
  decide +kernel

theorem step102074 : Forces 13 101 11 [1,2,0,0,0,7,0,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step102075 : Forces 13 101 11 [1,2,10,0,0,7,0,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step168032 : Forces 13 101 12 [1,2,0,10,0,7,0,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168033 : Forces 13 101 12 [1,2,11,10,0,7,0,6,0,8,4,5] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step349987 : Forces 13 101 14 [1,2,0,10,11,7,0,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349988 : Forces 13 101 14 [1,2,13,10,11,7,0,6,0,8,4,5] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc),(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step404366 : Forces 13 101 15 [1,2,0,10,11,7,13,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404367 : Forces 13 101 15 [1,2,14,10,11,7,13,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404368 : Forces 13 101 15 [1,2,0,10,11,7,13,6,14,8,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step349989 : Forces 13 101 14 [1,2,0,10,11,7,13,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349990 : Forces 13 101 14 [1,2,0,10,11,7,0,6,13,8,4,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step255298 : Forces 13 101 13 [1,2,0,10,11,7,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step349987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349989⟩, True.intro⟩, step349990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168034 : Forces 13 101 12 [1,2,0,10,11,7,0,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255298
  decide +kernel

theorem step168035 : Forces 13 101 12 [1,2,0,10,0,7,11,6,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step168036 : Forces 13 101 12 [1,2,0,10,0,7,0,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step102076 : Forces 13 101 11 [1,2,0,10,0,7,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step168032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168033⟩, True.intro⟩, step168034⟩, True.intro⟩, step168035⟩, True.intro⟩, step168036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102077 : Forces 13 101 11 [1,2,0,0,10,7,0,6,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step102078 : Forces 13 101 11 [1,2,0,0,0,7,10,6,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step102079 : Forces 13 101 11 [1,2,0,0,0,7,0,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51344 : Forces 13 101 10 [1,2,0,0,0,7,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step102074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102075⟩, step102076⟩, step102077⟩, True.intro⟩, step102078⟩, True.intro⟩, step102079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22948 : Forces 13 101 9 [1,2,0,0,0,7,0,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51344
  decide +kernel

theorem step10657 : Forces 13 101 8 [1,2,0,0,0,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step22942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22943⟩, step22944⟩, step22945⟩, True.intro⟩, step22946⟩, True.intro⟩, step22947⟩, step22948⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
