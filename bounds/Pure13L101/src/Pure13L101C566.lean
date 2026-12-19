import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116529 : Forces 13 101 11 [1,3,0,0,0,8,0,6,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step116530 : Forces 13 101 11 [1,3,10,0,0,8,0,6,0,9,2,5] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step274232 : Forces 13 101 13 [1,3,0,10,0,8,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step274233 : Forces 13 101 13 [1,3,12,10,0,8,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360637 : Forces 13 101 14 [1,3,0,10,12,8,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360638 : Forces 13 101 14 [1,3,13,10,12,8,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409731 : Forces 13 101 15 [1,3,0,10,12,8,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409732 : Forces 13 101 15 [1,3,14,10,12,8,13,6,0,9,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step409733 : Forces 13 101 15 [1,3,0,10,12,8,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step360639 : Forces 13 101 14 [1,3,0,10,12,8,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360640 : Forces 13 101 14 [1,3,0,10,12,8,0,6,13,9,2,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step274234 : Forces 13 101 13 [1,3,0,10,12,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360639⟩, True.intro⟩, step360640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360641 : Forces 13 101 14 [1,3,0,10,0,8,12,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360642 : Forces 13 101 14 [1,3,13,10,0,8,12,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409734 : Forces 13 101 15 [1,3,0,10,13,8,12,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409735 : Forces 13 101 15 [1,3,14,10,13,8,12,6,0,9,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409736 : Forces 13 101 15 [1,3,0,10,13,8,12,6,14,9,2,5] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step360643 : Forces 13 101 14 [1,3,0,10,13,8,12,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360644 : Forces 13 101 14 [1,3,0,10,0,8,12,6,13,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step274235 : Forces 13 101 13 [1,3,0,10,0,8,12,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360642⟩, True.intro⟩, step360643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274236 : Forces 13 101 13 [1,3,0,10,0,8,0,6,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step185884 : Forces 13 101 12 [1,3,0,10,0,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step274232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274233⟩, True.intro⟩, step274234⟩, True.intro⟩, step274235⟩, True.intro⟩, step274236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116531 : Forces 13 101 11 [1,3,0,10,0,8,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185884
  decide +kernel

theorem step274237 : Forces 13 101 13 [1,3,0,0,10,8,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step274238 : Forces 13 101 13 [1,3,12,0,10,8,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360645 : Forces 13 101 14 [1,3,0,12,10,8,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360646 : Forces 13 101 14 [1,3,13,12,10,8,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409737 : Forces 13 101 15 [1,3,0,12,10,8,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409738 : Forces 13 101 15 [1,3,14,12,10,8,13,6,0,9,2,5] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step409739 : Forces 13 101 15 [1,3,0,12,10,8,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step360647 : Forces 13 101 14 [1,3,0,12,10,8,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360648 : Forces 13 101 14 [1,3,0,12,10,8,0,6,13,9,2,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step274239 : Forces 13 101 13 [1,3,0,12,10,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360647⟩, True.intro⟩, step360648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274240 : Forces 13 101 13 [1,3,0,0,10,8,12,6,0,9,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step274241 : Forces 13 101 13 [1,3,0,0,10,8,0,6,12,9,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step185885 : Forces 13 101 12 [1,3,0,0,10,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step274237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274238⟩, step274239⟩, True.intro⟩, True.intro⟩, step274240⟩, True.intro⟩, step274241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116532 : Forces 13 101 11 [1,3,0,0,10,8,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185885
  decide +kernel

theorem step116533 : Forces 13 101 11 [1,3,0,0,0,8,10,6,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step116534 : Forces 13 101 11 [1,3,0,0,0,8,0,6,10,9,2,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step62914 : Forces 13 101 10 [1,3,0,0,0,8,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step116529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116530⟩, step116531⟩, step116532⟩, True.intro⟩, step116533⟩, True.intro⟩, step116534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62915 : Forces 13 101 10 [1,3,0,0,0,0,8,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step62916 : Forces 13 101 10 [1,3,9,0,0,0,8,6,0,0,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x6494a46962108),(6667,p 0x94a46962108)] ?_
  decide +kernel

theorem step116535 : Forces 13 101 11 [1,3,0,9,0,0,8,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step116536 : Forces 13 101 11 [1,3,10,9,0,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185886 : Forces 13 101 12 [1,3,0,9,10,0,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185887 : Forces 13 101 12 [1,3,11,9,10,0,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step185888 : Forces 13 101 12 [1,3,0,9,10,11,8,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274242 : Forces 13 101 13 [1,3,0,9,10,0,8,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274243 : Forces 13 101 13 [1,3,12,9,10,0,8,6,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360649 : Forces 13 101 14 [1,3,0,9,10,12,8,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360650 : Forces 13 101 14 [1,3,13,9,10,12,8,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360651 : Forces 13 101 14 [1,3,0,9,10,12,8,6,11,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274244 : Forces 13 101 13 [1,3,0,9,10,12,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274245 : Forces 13 101 13 [1,3,0,9,10,0,8,6,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185889 : Forces 13 101 12 [1,3,0,9,10,0,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274243⟩, True.intro⟩, True.intro⟩, step274244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274246 : Forces 13 101 13 [1,3,0,9,10,0,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step274247 : Forces 13 101 13 [1,3,12,9,10,0,8,6,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step434660 : Forces 13 101 16 [1,3,0,9,10,12,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434661 : Forces 13 101 16 [1,3,15,9,10,12,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434662 : Forces 13 101 16 [1,3,0,9,10,12,8,6,15,11,2,5] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step409740 : Forces 13 101 15 [1,3,0,9,10,12,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step434660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360652 : Forces 13 101 14 [1,3,0,9,10,12,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409740
  decide +kernel

theorem step274248 : Forces 13 101 13 [1,3,0,9,10,12,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360652
  decide +kernel

theorem step274249 : Forces 13 101 13 [1,3,0,9,10,0,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185890 : Forces 13 101 12 [1,3,0,9,10,0,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274247⟩, True.intro⟩, True.intro⟩, step274248⟩, True.intro⟩, True.intro⟩, step274249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116537 : Forces 13 101 11 [1,3,0,9,10,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185887⟩, True.intro⟩, True.intro⟩, step185888⟩, True.intro⟩, True.intro⟩, step185889⟩, step185890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185891 : Forces 13 101 12 [1,3,0,9,0,10,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185892 : Forces 13 101 12 [1,3,11,9,0,10,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step274250 : Forces 13 101 13 [1,3,0,9,11,10,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274251 : Forces 13 101 13 [1,3,12,9,11,10,8,6,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step274252 : Forces 13 101 13 [1,3,0,9,11,10,8,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274253 : Forces 13 101 13 [1,3,0,9,11,10,8,6,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185893 : Forces 13 101 12 [1,3,0,9,11,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274252⟩, step274253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274254 : Forces 13 101 13 [1,3,0,9,0,10,8,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274255 : Forces 13 101 13 [1,3,12,9,0,10,8,6,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360653 : Forces 13 101 14 [1,3,0,9,12,10,8,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360654 : Forces 13 101 14 [1,3,13,9,12,10,8,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360655 : Forces 13 101 14 [1,3,0,9,12,10,8,6,11,13,2,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step274256 : Forces 13 101 13 [1,3,0,9,12,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274257 : Forces 13 101 13 [1,3,0,9,0,10,8,6,11,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185894 : Forces 13 101 12 [1,3,0,9,0,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274255⟩, True.intro⟩, step274256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185895 : Forces 13 101 12 [1,3,0,9,0,10,8,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116538 : Forces 13 101 11 [1,3,0,9,0,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185892⟩, True.intro⟩, step185893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185894⟩, step185895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185896 : Forces 13 101 12 [1,3,0,9,0,0,8,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185897 : Forces 13 101 12 [1,3,11,9,0,0,8,6,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step274258 : Forces 13 101 13 [1,3,0,9,11,0,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274259 : Forces 13 101 13 [1,3,12,9,11,0,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274260 : Forces 13 101 13 [1,3,0,9,11,12,8,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274261 : Forces 13 101 13 [1,3,0,9,11,0,8,6,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185898 : Forces 13 101 12 [1,3,0,9,11,0,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274259⟩, True.intro⟩, True.intro⟩, step274260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274262 : Forces 13 101 13 [1,3,0,9,0,11,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274263 : Forces 13 101 13 [1,3,12,9,0,11,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360656 : Forces 13 101 14 [1,3,0,9,12,11,8,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360657 : Forces 13 101 14 [1,3,13,9,12,11,8,6,10,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360658 : Forces 13 101 14 [1,3,0,9,12,11,8,6,10,13,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step274264 : Forces 13 101 13 [1,3,0,9,12,11,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274265 : Forces 13 101 13 [1,3,0,9,0,11,8,6,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185899 : Forces 13 101 12 [1,3,0,9,0,11,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274263⟩, True.intro⟩, step274264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185900 : Forces 13 101 12 [1,3,0,9,0,0,8,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116539 : Forces 13 101 11 [1,3,0,9,0,0,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185897⟩, True.intro⟩, step185898⟩, step185899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185901 : Forces 13 101 12 [1,3,0,9,0,0,8,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step185902 : Forces 13 101 12 [1,3,11,9,0,0,8,6,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step360659 : Forces 13 101 14 [1,3,0,9,11,0,8,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360660 : Forces 13 101 14 [1,3,13,9,11,0,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434663 : Forces 13 101 16 [1,3,0,9,11,13,8,6,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434664 : Forces 13 101 16 [1,3,15,9,11,13,8,6,0,10,2,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step434665 : Forces 13 101 16 [1,3,0,9,11,13,8,6,15,10,2,5] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step409741 : Forces 13 101 15 [1,3,0,9,11,13,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step434663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360661 : Forces 13 101 14 [1,3,0,9,11,13,8,6,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step409741
  decide +kernel

theorem step360662 : Forces 13 101 14 [1,3,0,9,11,0,8,6,13,10,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step274266 : Forces 13 101 13 [1,3,0,9,11,0,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360660⟩, True.intro⟩, True.intro⟩, step360661⟩, True.intro⟩, True.intro⟩, step360662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185903 : Forces 13 101 12 [1,3,0,9,11,0,8,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274266
  decide +kernel

theorem step360663 : Forces 13 101 14 [1,3,0,9,0,11,8,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360664 : Forces 13 101 14 [1,3,13,9,0,11,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434666 : Forces 13 101 16 [1,3,0,9,13,11,8,6,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434667 : Forces 13 101 16 [1,3,15,9,13,11,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step434668 : Forces 13 101 16 [1,3,0,9,13,11,8,6,15,10,2,5] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step409742 : Forces 13 101 15 [1,3,0,9,13,11,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step434666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360665 : Forces 13 101 14 [1,3,0,9,13,11,8,6,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step409742
  decide +kernel

theorem step360666 : Forces 13 101 14 [1,3,0,9,0,11,8,6,13,10,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step274267 : Forces 13 101 13 [1,3,0,9,0,11,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360664⟩, True.intro⟩, step360665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185904 : Forces 13 101 12 [1,3,0,9,0,11,8,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274267
  decide +kernel

theorem step185905 : Forces 13 101 12 [1,3,0,9,0,0,8,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116540 : Forces 13 101 11 [1,3,0,9,0,0,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step185901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185902⟩, True.intro⟩, step185903⟩, step185904⟩, True.intro⟩, True.intro⟩, step185905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62917 : Forces 13 101 10 [1,3,0,9,0,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116536⟩, True.intro⟩, step116537⟩, step116538⟩, True.intro⟩, True.intro⟩, step116539⟩, step116540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116541 : Forces 13 101 11 [1,3,0,0,9,0,8,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step116542 : Forces 13 101 11 [1,3,10,0,9,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185906 : Forces 13 101 12 [1,3,0,10,9,0,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185907 : Forces 13 101 12 [1,3,11,10,9,0,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step185908 : Forces 13 101 12 [1,3,0,10,9,11,8,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274268 : Forces 13 101 13 [1,3,0,10,9,0,8,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274269 : Forces 13 101 13 [1,3,12,10,9,0,8,6,11,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step360667 : Forces 13 101 14 [1,3,0,10,9,12,8,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360668 : Forces 13 101 14 [1,3,13,10,9,12,8,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360669 : Forces 13 101 14 [1,3,0,10,9,12,8,6,11,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274270 : Forces 13 101 13 [1,3,0,10,9,12,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274271 : Forces 13 101 13 [1,3,0,10,9,0,8,6,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185909 : Forces 13 101 12 [1,3,0,10,9,0,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274269⟩, True.intro⟩, True.intro⟩, step274270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274272 : Forces 13 101 13 [1,3,0,10,9,0,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step274273 : Forces 13 101 13 [1,3,12,10,9,0,8,6,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step434669 : Forces 13 101 16 [1,3,0,10,9,12,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434670 : Forces 13 101 16 [1,3,15,10,9,12,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434671 : Forces 13 101 16 [1,3,0,10,9,12,8,6,15,11,2,5] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step409743 : Forces 13 101 15 [1,3,0,10,9,12,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step434669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360670 : Forces 13 101 14 [1,3,0,10,9,12,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409743
  decide +kernel

theorem step274274 : Forces 13 101 13 [1,3,0,10,9,12,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360670
  decide +kernel

theorem step274275 : Forces 13 101 13 [1,3,0,10,9,0,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185910 : Forces 13 101 12 [1,3,0,10,9,0,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274273⟩, True.intro⟩, True.intro⟩, step274274⟩, True.intro⟩, True.intro⟩, step274275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116543 : Forces 13 101 11 [1,3,0,10,9,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185907⟩, True.intro⟩, True.intro⟩, step185908⟩, True.intro⟩, True.intro⟩, step185909⟩, step185910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185911 : Forces 13 101 12 [1,3,0,0,9,10,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185912 : Forces 13 101 12 [1,3,11,0,9,10,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step274276 : Forces 13 101 13 [1,3,0,11,9,10,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274277 : Forces 13 101 13 [1,3,12,11,9,10,8,6,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274278 : Forces 13 101 13 [1,3,0,11,9,10,8,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274279 : Forces 13 101 13 [1,3,0,11,9,10,8,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185913 : Forces 13 101 12 [1,3,0,11,9,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274278⟩, step274279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274280 : Forces 13 101 13 [1,3,0,0,9,10,8,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360671 : Forces 13 101 14 [1,3,12,0,9,10,8,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360672 : Forces 13 101 14 [1,3,12,13,9,10,8,6,11,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step360673 : Forces 13 101 14 [1,3,12,0,9,10,8,6,11,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step274281 : Forces 13 101 13 [1,3,12,0,9,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360674 : Forces 13 101 14 [1,3,0,12,9,10,8,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360675 : Forces 13 101 14 [1,3,13,12,9,10,8,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360676 : Forces 13 101 14 [1,3,0,12,9,10,8,6,11,13,2,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step274282 : Forces 13 101 13 [1,3,0,12,9,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274283 : Forces 13 101 13 [1,3,0,0,9,10,8,6,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185914 : Forces 13 101 12 [1,3,0,0,9,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274281⟩, step274282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185915 : Forces 13 101 12 [1,3,0,0,9,10,8,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116544 : Forces 13 101 11 [1,3,0,0,9,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185912⟩, step185913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185914⟩, step185915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185916 : Forces 13 101 12 [1,3,0,0,9,0,8,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185917 : Forces 13 101 12 [1,3,11,0,9,0,8,6,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step274284 : Forces 13 101 13 [1,3,0,11,9,0,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274285 : Forces 13 101 13 [1,3,12,11,9,0,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274286 : Forces 13 101 13 [1,3,0,11,9,12,8,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274287 : Forces 13 101 13 [1,3,0,11,9,0,8,6,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185918 : Forces 13 101 12 [1,3,0,11,9,0,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274285⟩, True.intro⟩, True.intro⟩, step274286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274288 : Forces 13 101 13 [1,3,0,0,9,11,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274289 : Forces 13 101 13 [1,3,12,0,9,11,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360677 : Forces 13 101 14 [1,3,0,12,9,11,8,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360678 : Forces 13 101 14 [1,3,13,12,9,11,8,6,10,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360679 : Forces 13 101 14 [1,3,0,12,9,11,8,6,10,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274290 : Forces 13 101 13 [1,3,0,12,9,11,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274291 : Forces 13 101 13 [1,3,0,0,9,11,8,6,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185919 : Forces 13 101 12 [1,3,0,0,9,11,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274289⟩, step274290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185920 : Forces 13 101 12 [1,3,0,0,9,0,8,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116545 : Forces 13 101 11 [1,3,0,0,9,0,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185917⟩, step185918⟩, True.intro⟩, step185919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185921 : Forces 13 101 12 [1,3,0,0,9,0,8,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step185922 : Forces 13 101 12 [1,3,11,0,9,0,8,6,0,10,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step360680 : Forces 13 101 14 [1,3,0,11,9,0,8,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360681 : Forces 13 101 14 [1,3,13,11,9,0,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434672 : Forces 13 101 16 [1,3,0,11,9,13,8,6,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434673 : Forces 13 101 16 [1,3,15,11,9,13,8,6,0,10,2,5] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step434674 : Forces 13 101 16 [1,3,0,11,9,13,8,6,15,10,2,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step409744 : Forces 13 101 15 [1,3,0,11,9,13,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step434672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360682 : Forces 13 101 14 [1,3,0,11,9,13,8,6,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step409744
  decide +kernel

theorem step360683 : Forces 13 101 14 [1,3,0,11,9,0,8,6,13,10,2,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step274292 : Forces 13 101 13 [1,3,0,11,9,0,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360681⟩, True.intro⟩, True.intro⟩, step360682⟩, True.intro⟩, True.intro⟩, step360683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185923 : Forces 13 101 12 [1,3,0,11,9,0,8,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274292
  decide +kernel

theorem step360684 : Forces 13 101 14 [1,3,0,0,9,11,8,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step360685 : Forces 13 101 14 [1,3,13,0,9,11,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step434675 : Forces 13 101 16 [1,3,0,13,9,11,8,6,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434676 : Forces 13 101 16 [1,3,15,13,9,11,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step434677 : Forces 13 101 16 [1,3,0,13,9,11,8,6,15,10,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step409745 : Forces 13 101 15 [1,3,0,13,9,11,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step434675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360686 : Forces 13 101 14 [1,3,0,13,9,11,8,6,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step409745
  decide +kernel

theorem step360687 : Forces 13 101 14 [1,3,0,0,9,11,8,6,13,10,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step274293 : Forces 13 101 13 [1,3,0,0,9,11,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360685⟩, step360686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185924 : Forces 13 101 12 [1,3,0,0,9,11,8,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274293
  decide +kernel

theorem step185925 : Forces 13 101 12 [1,3,0,0,9,0,8,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116546 : Forces 13 101 11 [1,3,0,0,9,0,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step185921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185922⟩, step185923⟩, True.intro⟩, step185924⟩, True.intro⟩, True.intro⟩, step185925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62918 : Forces 13 101 10 [1,3,0,0,9,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116542⟩, step116543⟩, True.intro⟩, step116544⟩, True.intro⟩, True.intro⟩, step116545⟩, step116546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116547 : Forces 13 101 11 [1,3,0,0,0,9,8,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step116548 : Forces 13 101 11 [1,3,10,0,0,9,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185926 : Forces 13 101 12 [1,3,0,10,0,9,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185927 : Forces 13 101 12 [1,3,11,10,0,9,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step274294 : Forces 13 101 13 [1,3,0,10,11,9,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274295 : Forces 13 101 13 [1,3,12,10,11,9,8,6,0,0,2,5] [] Required := by
  refine priced 10001 [(2105,p 0x195494a04a4e),(527,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step360688 : Forces 13 101 14 [1,3,0,10,11,9,8,6,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360689 : Forces 13 101 14 [1,3,13,10,11,9,8,6,12,0,2,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step360690 : Forces 13 101 14 [1,3,0,10,11,9,8,6,12,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274296 : Forces 13 101 13 [1,3,0,10,11,9,8,6,12,0,2,5] [] Required := by
  refine splitGap ?_ step360688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274297 : Forces 13 101 13 [1,3,0,10,11,9,8,6,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185928 : Forces 13 101 12 [1,3,0,10,11,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274296⟩, step274297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185929 : Forces 13 101 12 [1,3,0,10,0,9,8,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step274298 : Forces 13 101 13 [1,3,0,10,0,9,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step274299 : Forces 13 101 13 [1,3,12,10,0,9,8,6,0,11,2,5] [] Required := by
  refine priced 4 [(1,p 0x1529281a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step434678 : Forces 13 101 16 [1,3,0,10,12,9,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434679 : Forces 13 101 16 [1,3,15,10,12,9,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434680 : Forces 13 101 16 [1,3,0,10,12,9,8,6,15,11,2,5] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step409746 : Forces 13 101 15 [1,3,0,10,12,9,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step434678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360691 : Forces 13 101 14 [1,3,0,10,12,9,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409746
  decide +kernel

theorem step274300 : Forces 13 101 13 [1,3,0,10,12,9,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360691
  decide +kernel

theorem step274301 : Forces 13 101 13 [1,3,0,10,0,9,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185930 : Forces 13 101 12 [1,3,0,10,0,9,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274299⟩, True.intro⟩, step274300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116549 : Forces 13 101 11 [1,3,0,10,0,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185927⟩, True.intro⟩, step185928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185929⟩, step185930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185931 : Forces 13 101 12 [1,3,0,0,10,9,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185932 : Forces 13 101 12 [1,3,11,0,10,9,8,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step274302 : Forces 13 101 13 [1,3,0,11,10,9,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274303 : Forces 13 101 13 [1,3,12,11,10,9,8,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step360692 : Forces 13 101 14 [1,3,0,11,10,9,8,6,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360693 : Forces 13 101 14 [1,3,13,11,10,9,8,6,12,0,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step360694 : Forces 13 101 14 [1,3,0,11,10,9,8,6,12,13,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step274304 : Forces 13 101 13 [1,3,0,11,10,9,8,6,12,0,2,5] [] Required := by
  refine splitGap ?_ step360692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274305 : Forces 13 101 13 [1,3,0,11,10,9,8,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185933 : Forces 13 101 12 [1,3,0,11,10,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274304⟩, step274305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185934 : Forces 13 101 12 [1,3,0,0,10,9,8,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step274306 : Forces 13 101 13 [1,3,0,0,10,9,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step274307 : Forces 13 101 13 [1,3,12,0,10,9,8,6,0,11,2,5] [] Required := by
  refine priced 10001 [(667,p 0xc94940949c2908),(2666,p 0xa4a42908),(3334,p 0x2108)] ?_
  decide +kernel

theorem step434681 : Forces 13 101 16 [1,3,0,12,10,9,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434682 : Forces 13 101 16 [1,3,15,12,10,9,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434683 : Forces 13 101 16 [1,3,0,12,10,9,8,6,15,11,2,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step409747 : Forces 13 101 15 [1,3,0,12,10,9,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step434681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360695 : Forces 13 101 14 [1,3,0,12,10,9,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step409747
  decide +kernel

theorem step274308 : Forces 13 101 13 [1,3,0,12,10,9,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360695
  decide +kernel

theorem step274309 : Forces 13 101 13 [1,3,0,0,10,9,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185935 : Forces 13 101 12 [1,3,0,0,10,9,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274307⟩, step274308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116550 : Forces 13 101 11 [1,3,0,0,10,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185932⟩, step185933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185934⟩, step185935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185936 : Forces 13 101 12 [1,3,0,0,0,9,8,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185937 : Forces 13 101 12 [1,3,11,0,0,9,8,6,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step274310 : Forces 13 101 13 [1,3,0,11,0,9,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274311 : Forces 13 101 13 [1,3,12,11,0,9,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274312 : Forces 13 101 13 [1,3,0,11,12,9,8,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step274313 : Forces 13 101 13 [1,3,0,11,0,9,8,6,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185938 : Forces 13 101 12 [1,3,0,11,0,9,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274311⟩, True.intro⟩, step274312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274314 : Forces 13 101 13 [1,3,0,0,11,9,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274315 : Forces 13 101 13 [1,3,12,0,11,9,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274316 : Forces 13 101 13 [1,3,0,12,11,9,8,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step274317 : Forces 13 101 13 [1,3,0,0,11,9,8,6,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185939 : Forces 13 101 12 [1,3,0,0,11,9,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274315⟩, step274316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185940 : Forces 13 101 12 [1,3,0,0,0,9,8,6,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step116551 : Forces 13 101 11 [1,3,0,0,0,9,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185937⟩, step185938⟩, step185939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116552 : Forces 13 101 11 [1,3,0,0,0,9,8,6,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62919 : Forces 13 101 10 [1,3,0,0,0,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116548⟩, step116549⟩, step116550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116551⟩, step116552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116553 : Forces 13 101 11 [1,3,0,0,0,0,8,6,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step116554 : Forces 13 101 11 [1,3,10,0,0,0,8,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step185941 : Forces 13 101 12 [1,3,0,10,0,0,8,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185942 : Forces 13 101 12 [1,3,11,10,0,0,8,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274318 : Forces 13 101 13 [1,3,0,10,11,0,8,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274319 : Forces 13 101 13 [1,3,12,10,11,0,8,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274320 : Forces 13 101 13 [1,3,0,10,11,12,8,6,9,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274321 : Forces 13 101 13 [1,3,0,10,11,0,8,6,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185943 : Forces 13 101 12 [1,3,0,10,11,0,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274319⟩, True.intro⟩, True.intro⟩, step274320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274322 : Forces 13 101 13 [1,3,0,10,0,11,8,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274323 : Forces 13 101 13 [1,3,12,10,0,11,8,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274324 : Forces 13 101 13 [1,3,0,10,12,11,8,6,9,0,2,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step274325 : Forces 13 101 13 [1,3,0,10,0,11,8,6,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185944 : Forces 13 101 12 [1,3,0,10,0,11,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274323⟩, True.intro⟩, step274324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185945 : Forces 13 101 12 [1,3,0,10,0,0,8,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116555 : Forces 13 101 11 [1,3,0,10,0,0,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185942⟩, True.intro⟩, step185943⟩, step185944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185946 : Forces 13 101 12 [1,3,0,0,10,0,8,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185947 : Forces 13 101 12 [1,3,11,0,10,0,8,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274326 : Forces 13 101 13 [1,3,0,11,10,0,8,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274327 : Forces 13 101 13 [1,3,12,11,10,0,8,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360696 : Forces 13 101 14 [1,3,0,11,10,12,8,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step450555 : Forces 13 101 19 [1,3,13,11,10,12,8,6,9,0,2,5] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450556 : Forces 13 101 19 [1,3,13,11,10,12,8,6,9,18,2,5] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step449467 : Forces 13 101 18 [1,3,13,11,10,12,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step450555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445358 : Forces 13 101 17 [1,3,13,11,10,12,8,6,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step449467
  decide +kernel

theorem step434684 : Forces 13 101 16 [1,3,13,11,10,12,8,6,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step445358
  decide +kernel

theorem step409748 : Forces 13 101 15 [1,3,13,11,10,12,8,6,9,0,2,5] [] Required := by
  refine advance 7 9 ?_ step434684
  decide +kernel

theorem step360697 : Forces 13 101 14 [1,3,13,11,10,12,8,6,9,0,2,5] [] Required := by
  refine advance 6 8 ?_ step409748
  decide +kernel

theorem step360698 : Forces 13 101 14 [1,3,0,11,10,12,8,6,9,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274328 : Forces 13 101 13 [1,3,0,11,10,12,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274329 : Forces 13 101 13 [1,3,0,11,10,0,8,6,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185948 : Forces 13 101 12 [1,3,0,11,10,0,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274327⟩, True.intro⟩, True.intro⟩, step274328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274330 : Forces 13 101 13 [1,3,0,0,10,11,8,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274331 : Forces 13 101 13 [1,3,12,0,10,11,8,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360699 : Forces 13 101 14 [1,3,0,12,10,11,8,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360700 : Forces 13 101 14 [1,3,13,12,10,11,8,6,9,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step360701 : Forces 13 101 14 [1,3,0,12,10,11,8,6,9,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274332 : Forces 13 101 13 [1,3,0,12,10,11,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274333 : Forces 13 101 13 [1,3,0,0,10,11,8,6,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185949 : Forces 13 101 12 [1,3,0,0,10,11,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274331⟩, step274332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185950 : Forces 13 101 12 [1,3,0,0,10,0,8,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116556 : Forces 13 101 11 [1,3,0,0,10,0,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185947⟩, step185948⟩, True.intro⟩, step185949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185951 : Forces 13 101 12 [1,3,0,0,0,10,8,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185952 : Forces 13 101 12 [1,3,11,0,0,10,8,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274334 : Forces 13 101 13 [1,3,0,11,0,10,8,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274335 : Forces 13 101 13 [1,3,12,11,0,10,8,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274336 : Forces 13 101 13 [1,3,0,11,12,10,8,6,9,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274337 : Forces 13 101 13 [1,3,0,11,0,10,8,6,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185953 : Forces 13 101 12 [1,3,0,11,0,10,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274335⟩, True.intro⟩, step274336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274338 : Forces 13 101 13 [1,3,0,0,11,10,8,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274339 : Forces 13 101 13 [1,3,12,0,11,10,8,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274340 : Forces 13 101 13 [1,3,0,12,11,10,8,6,9,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step274341 : Forces 13 101 13 [1,3,0,0,11,10,8,6,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step185954 : Forces 13 101 12 [1,3,0,0,11,10,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274339⟩, step274340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185955 : Forces 13 101 12 [1,3,0,0,0,10,8,6,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116557 : Forces 13 101 11 [1,3,0,0,0,10,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185952⟩, step185953⟩, step185954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116558 : Forces 13 101 11 [1,3,0,0,0,0,8,6,9,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step62920 : Forces 13 101 10 [1,3,0,0,0,0,8,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step116553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116554⟩, step116555⟩, step116556⟩, step116557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62921 : Forces 13 101 10 [1,3,0,0,0,0,8,6,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step29529 : Forces 13 101 9 [1,3,0,0,0,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step62915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62916⟩, step62917⟩, step62918⟩, step62919⟩, True.intro⟩, True.intro⟩, step62920⟩, step62921⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
