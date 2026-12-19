import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93977 : Forces 13 101 10 [3,1,0,0,0,8,0,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93978 : Forces 13 101 10 [3,1,9,0,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x2e4a521ce7162108),(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step158013 : Forces 13 101 11 [3,1,0,9,0,8,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158014 : Forces 13 101 11 [3,1,10,9,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step241281 : Forces 13 101 12 [3,1,0,9,10,8,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step241282 : Forces 13 101 12 [3,1,11,9,10,8,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step241283 : Forces 13 101 12 [3,1,0,9,10,8,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241284 : Forces 13 101 12 [3,1,0,9,10,8,0,6,11,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step241285 : Forces 13 101 12 [3,1,0,9,10,8,0,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158015 : Forces 13 101 11 [3,1,0,9,10,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241283⟩, True.intro⟩, step241284⟩, step241285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241286 : Forces 13 101 12 [3,1,0,9,0,8,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241287 : Forces 13 101 12 [3,1,11,9,0,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step336794 : Forces 13 101 13 [3,1,0,9,11,8,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336795 : Forces 13 101 13 [3,1,12,9,11,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336796 : Forces 13 101 13 [3,1,0,9,11,8,10,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336797 : Forces 13 101 13 [3,1,0,9,11,8,10,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241288 : Forces 13 101 12 [3,1,0,9,11,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336796⟩, step336797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336798 : Forces 13 101 13 [3,1,0,9,0,8,10,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336799 : Forces 13 101 13 [3,1,12,9,0,8,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397500 : Forces 13 101 14 [3,1,0,9,12,8,10,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397501 : Forces 13 101 14 [3,1,13,9,12,8,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397502 : Forces 13 101 14 [3,1,0,9,12,8,10,6,11,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336800 : Forces 13 101 13 [3,1,0,9,12,8,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step397500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336801 : Forces 13 101 13 [3,1,0,9,0,8,10,6,11,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241289 : Forces 13 101 12 [3,1,0,9,0,8,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step336798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336799⟩, True.intro⟩, step336800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241290 : Forces 13 101 12 [3,1,0,9,0,8,10,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158016 : Forces 13 101 11 [3,1,0,9,0,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241287⟩, True.intro⟩, step241288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241289⟩, step241290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241291 : Forces 13 101 12 [3,1,0,9,0,8,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241292 : Forces 13 101 12 [3,1,11,9,0,8,0,6,10,0,2,5] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step241293 : Forces 13 101 12 [3,1,0,9,11,8,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336802 : Forces 13 101 13 [3,1,0,9,0,8,11,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336803 : Forces 13 101 13 [3,1,12,9,0,8,11,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336804 : Forces 13 101 13 [3,1,0,9,12,8,11,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step336805 : Forces 13 101 13 [3,1,0,9,0,8,11,6,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241294 : Forces 13 101 12 [3,1,0,9,0,8,11,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336803⟩, True.intro⟩, step336804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241295 : Forces 13 101 12 [3,1,0,9,0,8,0,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158017 : Forces 13 101 11 [3,1,0,9,0,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241292⟩, True.intro⟩, step241293⟩, True.intro⟩, step241294⟩, True.intro⟩, True.intro⟩, step241295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241296 : Forces 13 101 12 [3,1,0,9,0,8,0,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241297 : Forces 13 101 12 [3,1,11,9,0,8,0,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397503 : Forces 13 101 14 [3,1,0,9,11,8,0,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397504 : Forces 13 101 14 [3,1,13,9,11,8,0,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397505 : Forces 13 101 14 [3,1,0,9,11,8,13,6,0,10,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step397506 : Forces 13 101 14 [3,1,0,9,11,8,0,6,13,10,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step336806 : Forces 13 101 13 [3,1,0,9,11,8,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step397503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397505⟩, True.intro⟩, step397506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241298 : Forces 13 101 12 [3,1,0,9,11,8,0,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336806
  decide +kernel

theorem step241299 : Forces 13 101 12 [3,1,0,9,0,8,11,6,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step241300 : Forces 13 101 12 [3,1,0,9,0,8,0,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158018 : Forces 13 101 11 [3,1,0,9,0,8,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step241296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241297⟩, True.intro⟩, step241298⟩, True.intro⟩, step241299⟩, True.intro⟩, step241300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93979 : Forces 13 101 10 [3,1,0,9,0,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158014⟩, True.intro⟩, step158015⟩, True.intro⟩, step158016⟩, True.intro⟩, step158017⟩, step158018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158019 : Forces 13 101 11 [3,1,0,0,9,8,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158020 : Forces 13 101 11 [3,1,10,0,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a0992730839478c41862083102),(454,p 0x65325282239cc2c420c2104),(2273,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step241301 : Forces 13 101 12 [3,1,0,10,9,8,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step241302 : Forces 13 101 12 [3,1,11,10,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step241303 : Forces 13 101 12 [3,1,0,10,9,8,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step241304 : Forces 13 101 12 [3,1,0,10,9,8,0,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step336807 : Forces 13 101 13 [3,1,0,10,9,8,0,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step336808 : Forces 13 101 13 [3,1,12,10,9,8,0,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336809 : Forces 13 101 13 [3,1,0,10,9,8,12,6,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step336810 : Forces 13 101 13 [3,1,0,10,9,8,0,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241305 : Forces 13 101 12 [3,1,0,10,9,8,0,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336809⟩, True.intro⟩, step336810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158021 : Forces 13 101 11 [3,1,0,10,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241303⟩, True.intro⟩, step241304⟩, step241305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241306 : Forces 13 101 12 [3,1,0,0,9,8,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241307 : Forces 13 101 12 [3,1,11,0,9,8,10,6,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step336811 : Forces 13 101 13 [3,1,0,11,9,8,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336812 : Forces 13 101 13 [3,1,12,11,9,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336813 : Forces 13 101 13 [3,1,0,11,9,8,10,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step397507 : Forces 13 101 14 [3,1,0,11,9,8,10,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397508 : Forces 13 101 14 [3,1,13,11,9,8,10,6,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397509 : Forces 13 101 14 [3,1,0,11,9,8,10,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step336814 : Forces 13 101 13 [3,1,0,11,9,8,10,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step397507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241308 : Forces 13 101 12 [3,1,0,11,9,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336813⟩, step336814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241309 : Forces 13 101 12 [3,1,0,0,9,8,10,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step241310 : Forces 13 101 12 [3,1,0,0,9,8,10,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158022 : Forces 13 101 11 [3,1,0,0,9,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241307⟩, step241308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241309⟩, step241310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241311 : Forces 13 101 12 [3,1,0,0,9,8,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step241312 : Forces 13 101 12 [3,1,11,0,9,8,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step241313 : Forces 13 101 12 [3,1,0,11,9,8,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step241314 : Forces 13 101 12 [3,1,0,0,9,8,11,6,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step241315 : Forces 13 101 12 [3,1,0,0,9,8,0,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step158023 : Forces 13 101 11 [3,1,0,0,9,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241312⟩, step241313⟩, True.intro⟩, True.intro⟩, step241314⟩, True.intro⟩, True.intro⟩, step241315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158024 : Forces 13 101 11 [3,1,0,0,9,8,0,6,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step93980 : Forces 13 101 10 [3,1,0,0,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158020⟩, step158021⟩, True.intro⟩, True.intro⟩, step158022⟩, True.intro⟩, step158023⟩, step158024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158025 : Forces 13 101 11 [3,1,0,0,0,8,9,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step158026 : Forces 13 101 11 [3,1,10,0,0,8,9,6,0,0,2,5] [] Required := by
  refine priced 10001 [(1667,p 0xcaa4a5025271a58841842082102),(1666,p 0x5d32528162108)] ?_
  decide +kernel

theorem step241316 : Forces 13 101 12 [3,1,0,10,0,8,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241317 : Forces 13 101 12 [3,1,11,10,0,8,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336815 : Forces 13 101 13 [3,1,0,10,11,8,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336816 : Forces 13 101 13 [3,1,12,10,11,8,9,6,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step336817 : Forces 13 101 13 [3,1,0,10,11,8,9,6,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336818 : Forces 13 101 13 [3,1,0,10,11,8,9,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241318 : Forces 13 101 12 [3,1,0,10,11,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336817⟩, step336818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241319 : Forces 13 101 12 [3,1,0,10,0,8,9,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step336819 : Forces 13 101 13 [3,1,0,10,0,8,9,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336820 : Forces 13 101 13 [3,1,12,10,0,8,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429674 : Forces 13 101 15 [3,1,0,10,12,8,9,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429675 : Forces 13 101 15 [3,1,14,10,12,8,9,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429676 : Forces 13 101 15 [3,1,0,10,12,8,9,6,14,11,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step397510 : Forces 13 101 14 [3,1,0,10,12,8,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step429674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336821 : Forces 13 101 13 [3,1,0,10,12,8,9,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397510
  decide +kernel

theorem step336822 : Forces 13 101 13 [3,1,0,10,0,8,9,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241320 : Forces 13 101 12 [3,1,0,10,0,8,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336820⟩, True.intro⟩, step336821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158027 : Forces 13 101 11 [3,1,0,10,0,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241317⟩, True.intro⟩, step241318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241319⟩, step241320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241321 : Forces 13 101 12 [3,1,0,0,10,8,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241322 : Forces 13 101 12 [3,1,11,0,10,8,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336823 : Forces 13 101 13 [3,1,0,11,10,8,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336824 : Forces 13 101 13 [3,1,12,11,10,8,9,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step336825 : Forces 13 101 13 [3,1,0,11,10,8,9,6,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step397511 : Forces 13 101 14 [3,1,0,11,10,8,9,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397512 : Forces 13 101 14 [3,1,13,11,10,8,9,6,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397513 : Forces 13 101 14 [3,1,0,11,10,8,9,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step336826 : Forces 13 101 13 [3,1,0,11,10,8,9,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step397511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241323 : Forces 13 101 12 [3,1,0,11,10,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336825⟩, step336826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241324 : Forces 13 101 12 [3,1,0,0,10,8,9,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241325 : Forces 13 101 12 [3,1,0,0,10,8,9,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158028 : Forces 13 101 11 [3,1,0,0,10,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241322⟩, step241323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241324⟩, step241325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241326 : Forces 13 101 12 [3,1,0,0,0,8,9,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241327 : Forces 13 101 12 [3,1,11,0,0,8,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336827 : Forces 13 101 13 [3,1,0,11,0,8,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336828 : Forces 13 101 13 [3,1,12,11,0,8,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336829 : Forces 13 101 13 [3,1,0,11,12,8,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336830 : Forces 13 101 13 [3,1,0,11,0,8,9,6,10,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241328 : Forces 13 101 12 [3,1,0,11,0,8,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336828⟩, True.intro⟩, step336829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336831 : Forces 13 101 13 [3,1,0,0,11,8,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336832 : Forces 13 101 13 [3,1,12,0,11,8,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336833 : Forces 13 101 13 [3,1,0,12,11,8,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336834 : Forces 13 101 13 [3,1,0,0,11,8,9,6,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241329 : Forces 13 101 12 [3,1,0,0,11,8,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336832⟩, step336833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241330 : Forces 13 101 12 [3,1,0,0,0,8,9,6,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step158029 : Forces 13 101 11 [3,1,0,0,0,8,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241327⟩, step241328⟩, step241329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158030 : Forces 13 101 11 [3,1,0,0,0,8,9,6,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step93981 : Forces 13 101 10 [3,1,0,0,0,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158026⟩, step158027⟩, step158028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158029⟩, step158030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158031 : Forces 13 101 11 [3,1,0,0,0,8,0,6,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step158032 : Forces 13 101 11 [3,1,10,0,0,8,0,6,9,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x16a50f1ce61a2108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step241331 : Forces 13 101 12 [3,1,0,10,0,8,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241332 : Forces 13 101 12 [3,1,11,10,0,8,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step241333 : Forces 13 101 12 [3,1,0,10,11,8,0,6,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336835 : Forces 13 101 13 [3,1,0,10,0,8,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336836 : Forces 13 101 13 [3,1,12,10,0,8,11,6,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step336837 : Forces 13 101 13 [3,1,0,10,12,8,11,6,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step336838 : Forces 13 101 13 [3,1,0,10,0,8,11,6,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241334 : Forces 13 101 12 [3,1,0,10,0,8,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step336835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336836⟩, True.intro⟩, step336837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241335 : Forces 13 101 12 [3,1,0,10,0,8,0,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158033 : Forces 13 101 11 [3,1,0,10,0,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step241331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241332⟩, True.intro⟩, step241333⟩, True.intro⟩, step241334⟩, True.intro⟩, True.intro⟩, step241335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241336 : Forces 13 101 12 [3,1,0,0,10,8,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step241337 : Forces 13 101 12 [3,1,11,0,10,8,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step241338 : Forces 13 101 12 [3,1,0,11,10,8,0,6,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336839 : Forces 13 101 13 [3,1,0,0,10,8,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336840 : Forces 13 101 13 [3,1,12,0,10,8,11,6,9,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336841 : Forces 13 101 13 [3,1,0,12,10,8,11,6,9,0,2,5] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step336842 : Forces 13 101 13 [3,1,0,0,10,8,11,6,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241339 : Forces 13 101 12 [3,1,0,0,10,8,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step336839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336840⟩, step336841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241340 : Forces 13 101 12 [3,1,0,0,10,8,0,6,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158034 : Forces 13 101 11 [3,1,0,0,10,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step241336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241337⟩, step241338⟩, True.intro⟩, True.intro⟩, step241339⟩, True.intro⟩, True.intro⟩, step241340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241341 : Forces 13 101 12 [3,1,0,0,0,8,10,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241342 : Forces 13 101 12 [3,1,11,0,0,8,10,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step336843 : Forces 13 101 13 [3,1,0,11,0,8,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336844 : Forces 13 101 13 [3,1,12,11,0,8,10,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397514 : Forces 13 101 14 [3,1,0,11,12,8,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397515 : Forces 13 101 14 [3,1,13,11,12,8,10,6,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step397516 : Forces 13 101 14 [3,1,0,11,12,8,10,6,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336845 : Forces 13 101 13 [3,1,0,11,12,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step397514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336846 : Forces 13 101 13 [3,1,0,11,0,8,10,6,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241343 : Forces 13 101 12 [3,1,0,11,0,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step336843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336844⟩, True.intro⟩, step336845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336847 : Forces 13 101 13 [3,1,0,0,11,8,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336848 : Forces 13 101 13 [3,1,12,0,11,8,10,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336849 : Forces 13 101 13 [3,1,0,12,11,8,10,6,9,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336850 : Forces 13 101 13 [3,1,0,0,11,8,10,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241344 : Forces 13 101 12 [3,1,0,0,11,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step336847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336848⟩, step336849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241345 : Forces 13 101 12 [3,1,0,0,0,8,10,6,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158035 : Forces 13 101 11 [3,1,0,0,0,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step241341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241342⟩, step241343⟩, step241344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158036 : Forces 13 101 11 [3,1,0,0,0,8,0,6,9,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93982 : Forces 13 101 10 [3,1,0,0,0,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step158031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158032⟩, step158033⟩, step158034⟩, True.intro⟩, step158035⟩, True.intro⟩, True.intro⟩, step158036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158037 : Forces 13 101 11 [3,1,0,0,0,8,0,6,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step158038 : Forces 13 101 11 [3,1,10,0,0,8,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step336851 : Forces 13 101 13 [3,1,0,10,0,8,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step336852 : Forces 13 101 13 [3,1,12,10,0,8,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step397517 : Forces 13 101 14 [3,1,0,10,12,8,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397518 : Forces 13 101 14 [3,1,13,10,12,8,0,6,0,9,2,5] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step429677 : Forces 13 101 15 [3,1,0,10,12,8,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429678 : Forces 13 101 15 [3,1,14,10,12,8,13,6,0,9,2,5] [] Required := by
  refine priced 4 [(1,p 0x2e4a50)] ?_
  decide +kernel

theorem step429679 : Forces 13 101 15 [3,1,0,10,12,8,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step397519 : Forces 13 101 14 [3,1,0,10,12,8,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step429677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397520 : Forces 13 101 14 [3,1,0,10,12,8,0,6,13,9,2,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step336853 : Forces 13 101 13 [3,1,0,10,12,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step397517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397519⟩, True.intro⟩, step397520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336854 : Forces 13 101 13 [3,1,0,10,0,8,12,6,0,9,2,5] [] Required := by
  refine priced 16 [(1,p 0x325a5025271e314824418820c2),(2,p 0x1725281a294824418818c2)] ?_
  decide +kernel

theorem step336855 : Forces 13 101 13 [3,1,0,10,0,8,0,6,12,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241346 : Forces 13 101 12 [3,1,0,10,0,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step336851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336852⟩, True.intro⟩, step336853⟩, True.intro⟩, step336854⟩, True.intro⟩, step336855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158039 : Forces 13 101 11 [3,1,0,10,0,8,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step241346
  decide +kernel

theorem step336856 : Forces 13 101 13 [3,1,0,0,10,8,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step336857 : Forces 13 101 13 [3,1,12,0,10,8,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step397521 : Forces 13 101 14 [3,1,0,12,10,8,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397522 : Forces 13 101 14 [3,1,13,12,10,8,0,6,0,9,2,5] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step429680 : Forces 13 101 15 [3,1,0,12,10,8,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429681 : Forces 13 101 15 [3,1,14,12,10,8,13,6,0,9,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step429682 : Forces 13 101 15 [3,1,0,12,10,8,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step397523 : Forces 13 101 14 [3,1,0,12,10,8,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step429680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397524 : Forces 13 101 14 [3,1,0,12,10,8,0,6,13,9,2,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step336858 : Forces 13 101 13 [3,1,0,12,10,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step397521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397523⟩, True.intro⟩, step397524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336859 : Forces 13 101 13 [3,1,0,0,10,8,12,6,0,9,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step336860 : Forces 13 101 13 [3,1,0,0,10,8,0,6,12,9,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step241347 : Forces 13 101 12 [3,1,0,0,10,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step336856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336857⟩, step336858⟩, True.intro⟩, True.intro⟩, step336859⟩, True.intro⟩, step336860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158040 : Forces 13 101 11 [3,1,0,0,10,8,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step241347
  decide +kernel

theorem step158041 : Forces 13 101 11 [3,1,0,0,0,8,10,6,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step158042 : Forces 13 101 11 [3,1,0,0,0,8,0,6,10,9,2,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93983 : Forces 13 101 10 [3,1,0,0,0,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step158037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158038⟩, step158039⟩, step158040⟩, True.intro⟩, step158041⟩, True.intro⟩, step158042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45801 : Forces 13 101 9 [3,1,0,0,0,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step93977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93978⟩, step93979⟩, step93980⟩, True.intro⟩, step93981⟩, True.intro⟩, step93982⟩, step93983⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
