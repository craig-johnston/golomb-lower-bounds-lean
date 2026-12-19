import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119089 : Forces 13 101 11 [1,6,0,4,0,0,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step119090 : Forces 13 101 11 [1,6,10,4,0,0,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step119091 : Forces 13 101 11 [1,6,0,4,10,0,0,8,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step276849 : Forces 13 101 13 [1,6,0,4,0,10,0,8,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step276850 : Forces 13 101 13 [1,6,12,4,0,10,0,8,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc3462902946),(1,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step361913 : Forces 13 101 14 [1,6,0,4,12,10,0,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361914 : Forces 13 101 14 [1,6,13,4,12,10,0,8,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x1729282241cc),(1,p 0x1525282241cc)] ?_
  decide +kernel

theorem step435087 : Forces 13 101 16 [1,6,0,4,12,10,13,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435088 : Forces 13 101 16 [1,6,15,4,12,10,13,8,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step435089 : Forces 13 101 16 [1,6,0,4,12,10,13,8,15,9,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step410534 : Forces 13 101 15 [1,6,0,4,12,10,13,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361915 : Forces 13 101 14 [1,6,0,4,12,10,13,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410534
  decide +kernel

theorem step361916 : Forces 13 101 14 [1,6,0,4,12,10,0,8,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step276851 : Forces 13 101 13 [1,6,0,4,12,10,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step361913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361915⟩, True.intro⟩, step361916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361917 : Forces 13 101 14 [1,6,0,4,0,10,12,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361918 : Forces 13 101 14 [1,6,13,4,0,10,12,8,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step435090 : Forces 13 101 16 [1,6,0,4,13,10,12,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435091 : Forces 13 101 16 [1,6,15,4,13,10,12,8,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435092 : Forces 13 101 16 [1,6,0,4,13,10,12,8,15,9,2,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step410535 : Forces 13 101 15 [1,6,0,4,13,10,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361919 : Forces 13 101 14 [1,6,0,4,13,10,12,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410535
  decide +kernel

theorem step361920 : Forces 13 101 14 [1,6,0,4,0,10,12,8,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step276852 : Forces 13 101 13 [1,6,0,4,0,10,12,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step361917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361918⟩, True.intro⟩, step361919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276853 : Forces 13 101 13 [1,6,0,4,0,10,0,8,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step189278 : Forces 13 101 12 [1,6,0,4,0,10,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step276849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276850⟩, True.intro⟩, step276851⟩, True.intro⟩, step276852⟩, True.intro⟩, step276853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119092 : Forces 13 101 11 [1,6,0,4,0,10,0,8,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189278
  decide +kernel

theorem step276854 : Forces 13 101 13 [1,6,0,4,0,0,10,8,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step276855 : Forces 13 101 13 [1,6,12,4,0,0,10,8,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step361921 : Forces 13 101 14 [1,6,0,4,12,0,10,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361922 : Forces 13 101 14 [1,6,13,4,12,0,10,8,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0x1725281e318a),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step435093 : Forces 13 101 16 [1,6,0,4,12,13,10,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435094 : Forces 13 101 16 [1,6,15,4,12,13,10,8,0,9,2,3] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step435095 : Forces 13 101 16 [1,6,0,4,12,13,10,8,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step410536 : Forces 13 101 15 [1,6,0,4,12,13,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361923 : Forces 13 101 14 [1,6,0,4,12,13,10,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410536
  decide +kernel

theorem step361924 : Forces 13 101 14 [1,6,0,4,12,0,10,8,13,9,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] ?_
  decide +kernel

theorem step276856 : Forces 13 101 13 [1,6,0,4,12,0,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step361921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361922⟩, True.intro⟩, True.intro⟩, step361923⟩, True.intro⟩, True.intro⟩, step361924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361925 : Forces 13 101 14 [1,6,0,4,0,12,10,8,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361926 : Forces 13 101 14 [1,6,13,4,0,12,10,8,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x132528162948)] ?_
  decide +kernel

theorem step435096 : Forces 13 101 16 [1,6,0,4,13,12,10,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435097 : Forces 13 101 16 [1,6,15,4,13,12,10,8,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435098 : Forces 13 101 16 [1,6,0,4,13,12,10,8,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step410537 : Forces 13 101 15 [1,6,0,4,13,12,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361927 : Forces 13 101 14 [1,6,0,4,13,12,10,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410537
  decide +kernel

theorem step361928 : Forces 13 101 14 [1,6,0,4,0,12,10,8,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step276857 : Forces 13 101 13 [1,6,0,4,0,12,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step361925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361926⟩, True.intro⟩, step361927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276858 : Forces 13 101 13 [1,6,0,4,0,0,10,8,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step189279 : Forces 13 101 12 [1,6,0,4,0,0,10,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step276854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276855⟩, True.intro⟩, step276856⟩, step276857⟩, True.intro⟩, True.intro⟩, step276858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119093 : Forces 13 101 11 [1,6,0,4,0,0,10,8,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step189279
  decide +kernel

theorem step119094 : Forces 13 101 11 [1,6,0,4,0,0,0,8,10,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step64644 : Forces 13 101 10 [1,6,0,4,0,0,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step119089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119090⟩, True.intro⟩, step119091⟩, step119092⟩, step119093⟩, True.intro⟩, step119094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64645 : Forces 13 101 10 [1,6,0,4,0,0,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step64646 : Forces 13 101 10 [1,6,9,4,0,0,0,0,8,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step119095 : Forces 13 101 11 [1,6,0,4,9,0,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step119096 : Forces 13 101 11 [1,6,10,4,9,0,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step189280 : Forces 13 101 12 [1,6,0,4,9,10,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189281 : Forces 13 101 12 [1,6,11,4,9,10,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step276859 : Forces 13 101 13 [1,6,0,4,9,10,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276860 : Forces 13 101 13 [1,6,12,4,9,10,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step276861 : Forces 13 101 13 [1,6,0,4,9,10,11,12,8,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step435099 : Forces 13 101 16 [1,6,0,4,9,10,11,0,8,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435100 : Forces 13 101 16 [1,6,15,4,9,10,11,0,8,12,2,3] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step435101 : Forces 13 101 16 [1,6,0,4,9,10,11,15,8,12,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step410538 : Forces 13 101 15 [1,6,0,4,9,10,11,0,8,12,2,3] [] Required := by
  refine splitGap ?_ step435099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361929 : Forces 13 101 14 [1,6,0,4,9,10,11,0,8,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410538
  decide +kernel

theorem step276862 : Forces 13 101 13 [1,6,0,4,9,10,11,0,8,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361929
  decide +kernel

theorem step189282 : Forces 13 101 12 [1,6,0,4,9,10,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276861⟩, True.intro⟩, step276862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189283 : Forces 13 101 12 [1,6,0,4,9,10,0,11,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step189284 : Forces 13 101 12 [1,6,0,4,9,10,0,0,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119097 : Forces 13 101 11 [1,6,0,4,9,10,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step189280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189282⟩, step189283⟩, True.intro⟩, step189284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189285 : Forces 13 101 12 [1,6,0,4,9,0,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189286 : Forces 13 101 12 [1,6,11,4,9,0,10,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276863 : Forces 13 101 13 [1,6,0,4,9,11,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276864 : Forces 13 101 13 [1,6,12,4,9,11,10,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step276865 : Forces 13 101 13 [1,6,0,4,9,11,10,12,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step276866 : Forces 13 101 13 [1,6,0,4,9,11,10,0,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step189287 : Forces 13 101 12 [1,6,0,4,9,11,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276865⟩, True.intro⟩, step276866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276867 : Forces 13 101 13 [1,6,0,4,9,0,10,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276868 : Forces 13 101 13 [1,6,12,4,9,0,10,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step276869 : Forces 13 101 13 [1,6,0,4,9,12,10,11,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step276870 : Forces 13 101 13 [1,6,0,4,9,0,10,11,8,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step189288 : Forces 13 101 12 [1,6,0,4,9,0,10,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step276867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276868⟩, True.intro⟩, True.intro⟩, step276869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189289 : Forces 13 101 12 [1,6,0,4,9,0,10,0,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119098 : Forces 13 101 11 [1,6,0,4,9,0,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step189285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189286⟩, True.intro⟩, True.intro⟩, step189287⟩, True.intro⟩, step189288⟩, True.intro⟩, step189289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189290 : Forces 13 101 12 [1,6,0,4,9,0,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189291 : Forces 13 101 12 [1,6,11,4,9,0,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step276871 : Forces 13 101 13 [1,6,0,4,9,11,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276872 : Forces 13 101 13 [1,6,12,4,9,11,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410539 : Forces 13 101 15 [1,6,0,4,9,11,12,10,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410540 : Forces 13 101 15 [1,6,14,4,9,11,12,10,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step410541 : Forces 13 101 15 [1,6,0,4,9,11,12,10,8,14,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step361930 : Forces 13 101 14 [1,6,0,4,9,11,12,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step410539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276873 : Forces 13 101 13 [1,6,0,4,9,11,12,10,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361930
  decide +kernel

theorem step276874 : Forces 13 101 13 [1,6,0,4,9,11,0,10,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step189292 : Forces 13 101 12 [1,6,0,4,9,11,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step276871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276873⟩, True.intro⟩, True.intro⟩, step276874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276875 : Forces 13 101 13 [1,6,0,4,9,0,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276876 : Forces 13 101 13 [1,6,12,4,9,0,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276877 : Forces 13 101 13 [1,6,0,4,9,12,11,10,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step276878 : Forces 13 101 13 [1,6,0,4,9,0,11,10,8,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step189293 : Forces 13 101 12 [1,6,0,4,9,0,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step276875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276876⟩, True.intro⟩, True.intro⟩, step276877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189294 : Forces 13 101 12 [1,6,0,4,9,0,0,10,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119099 : Forces 13 101 11 [1,6,0,4,9,0,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step189290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189291⟩, True.intro⟩, True.intro⟩, step189292⟩, step189293⟩, True.intro⟩, True.intro⟩, step189294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119100 : Forces 13 101 11 [1,6,0,4,9,0,0,0,8,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x65344731439882c518828c2),(666,p 0x4d13c6314318824418820c2),(2667,p 0x89e318c)] ?_
  decide +kernel

theorem step64647 : Forces 13 101 10 [1,6,0,4,9,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119096⟩, True.intro⟩, True.intro⟩, step119097⟩, step119098⟩, step119099⟩, True.intro⟩, step119100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119101 : Forces 13 101 11 [1,6,0,4,0,9,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119102 : Forces 13 101 11 [1,6,10,4,0,9,0,0,8,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x64b5249a641cc3462902946)] ?_
  decide +kernel

theorem step189295 : Forces 13 101 12 [1,6,0,4,10,9,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189296 : Forces 13 101 12 [1,6,11,4,10,9,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step276879 : Forces 13 101 13 [1,6,0,4,10,9,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276880 : Forces 13 101 13 [1,6,12,4,10,9,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step276881 : Forces 13 101 13 [1,6,0,4,10,9,11,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276882 : Forces 13 101 13 [1,6,0,4,10,9,11,0,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189297 : Forces 13 101 12 [1,6,0,4,10,9,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276881⟩, True.intro⟩, step276882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189298 : Forces 13 101 12 [1,6,0,4,10,9,0,11,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step189299 : Forces 13 101 12 [1,6,0,4,10,9,0,0,8,11,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step119103 : Forces 13 101 11 [1,6,0,4,10,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step189295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189297⟩, step189298⟩, True.intro⟩, step189299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189300 : Forces 13 101 12 [1,6,0,4,0,9,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step276883 : Forces 13 101 13 [1,6,11,4,0,9,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step276884 : Forces 13 101 13 [1,6,11,4,12,9,10,0,8,0,2,3] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step276885 : Forces 13 101 13 [1,6,11,4,0,9,10,12,8,0,2,3] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step276886 : Forces 13 101 13 [1,6,11,4,0,9,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step189301 : Forces 13 101 12 [1,6,11,4,0,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276884⟩, True.intro⟩, True.intro⟩, step276885⟩, True.intro⟩, step276886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276887 : Forces 13 101 13 [1,6,0,4,11,9,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276888 : Forces 13 101 13 [1,6,12,4,11,9,10,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276889 : Forces 13 101 13 [1,6,0,4,11,9,10,12,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step276890 : Forces 13 101 13 [1,6,0,4,11,9,10,0,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step189302 : Forces 13 101 12 [1,6,0,4,11,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276889⟩, True.intro⟩, step276890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189303 : Forces 13 101 12 [1,6,0,4,0,9,10,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step189304 : Forces 13 101 12 [1,6,0,4,0,9,10,0,8,11,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step119104 : Forces 13 101 11 [1,6,0,4,0,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step189300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189301⟩, True.intro⟩, step189302⟩, True.intro⟩, True.intro⟩, step189303⟩, True.intro⟩, step189304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189305 : Forces 13 101 12 [1,6,0,4,0,9,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189306 : Forces 13 101 12 [1,6,11,4,0,9,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step276891 : Forces 13 101 13 [1,6,0,4,11,9,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276892 : Forces 13 101 13 [1,6,12,4,11,9,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step361931 : Forces 13 101 14 [1,6,0,4,11,9,12,10,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361932 : Forces 13 101 14 [1,6,13,4,11,9,12,10,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step361933 : Forces 13 101 14 [1,6,0,4,11,9,12,10,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step276893 : Forces 13 101 13 [1,6,0,4,11,9,12,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step361931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276894 : Forces 13 101 13 [1,6,0,4,11,9,0,10,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step189307 : Forces 13 101 12 [1,6,0,4,11,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step276891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276893⟩, True.intro⟩, True.intro⟩, step276894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276895 : Forces 13 101 13 [1,6,0,4,0,9,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276896 : Forces 13 101 13 [1,6,12,4,0,9,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276897 : Forces 13 101 13 [1,6,0,4,12,9,11,10,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step276898 : Forces 13 101 13 [1,6,0,4,0,9,11,10,8,12,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step189308 : Forces 13 101 12 [1,6,0,4,0,9,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step276895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276896⟩, True.intro⟩, step276897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189309 : Forces 13 101 12 [1,6,0,4,0,9,0,10,8,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119105 : Forces 13 101 11 [1,6,0,4,0,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step189305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189306⟩, True.intro⟩, step189307⟩, True.intro⟩, step189308⟩, True.intro⟩, True.intro⟩, step189309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189310 : Forces 13 101 12 [1,6,0,4,0,9,0,0,8,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189311 : Forces 13 101 12 [1,6,11,4,0,9,0,0,8,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189312 : Forces 13 101 12 [1,6,0,4,11,9,0,0,8,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step189313 : Forces 13 101 12 [1,6,0,4,0,9,11,0,8,10,2,3] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step189314 : Forces 13 101 12 [1,6,0,4,0,9,0,11,8,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119106 : Forces 13 101 11 [1,6,0,4,0,9,0,0,8,10,2,3] [] Required := by
  refine splitGap ?_ step189310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189311⟩, True.intro⟩, step189312⟩, True.intro⟩, step189313⟩, step189314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64648 : Forces 13 101 10 [1,6,0,4,0,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119102⟩, True.intro⟩, step119103⟩, True.intro⟩, step119104⟩, step119105⟩, True.intro⟩, step119106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119107 : Forces 13 101 11 [1,6,0,4,0,0,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step119108 : Forces 13 101 11 [1,6,10,4,0,0,9,0,8,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e44f18a40a51852882942),(1111,p 0x64c52499283913462902946)] ?_
  decide +kernel

theorem step189315 : Forces 13 101 12 [1,6,0,4,10,0,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189316 : Forces 13 101 12 [1,6,11,4,10,0,9,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step276899 : Forces 13 101 13 [1,6,0,4,10,11,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276900 : Forces 13 101 13 [1,6,12,4,10,11,9,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step276901 : Forces 13 101 13 [1,6,0,4,10,11,9,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276902 : Forces 13 101 13 [1,6,0,4,10,11,9,0,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189317 : Forces 13 101 12 [1,6,0,4,10,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276901⟩, True.intro⟩, step276902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276903 : Forces 13 101 13 [1,6,0,4,10,0,9,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276904 : Forces 13 101 13 [1,6,12,4,10,0,9,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step361934 : Forces 13 101 14 [1,6,0,4,10,12,9,11,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361935 : Forces 13 101 14 [1,6,13,4,10,12,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361936 : Forces 13 101 14 [1,6,0,4,10,12,9,11,8,13,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step276905 : Forces 13 101 13 [1,6,0,4,10,12,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step361934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276906 : Forces 13 101 13 [1,6,0,4,10,0,9,11,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189318 : Forces 13 101 12 [1,6,0,4,10,0,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step276903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276904⟩, True.intro⟩, True.intro⟩, step276905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276907 : Forces 13 101 13 [1,6,0,4,10,0,9,0,8,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step276908 : Forces 13 101 13 [1,6,12,4,10,0,9,0,8,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276909 : Forces 13 101 13 [1,6,0,4,10,12,9,0,8,11,2,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step276910 : Forces 13 101 13 [1,6,0,4,10,0,9,12,8,11,2,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step189319 : Forces 13 101 12 [1,6,0,4,10,0,9,0,8,11,2,3] [] Required := by
  refine splitGap ?_ step276907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276908⟩, True.intro⟩, True.intro⟩, step276909⟩, True.intro⟩, step276910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119109 : Forces 13 101 11 [1,6,0,4,10,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step189315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189316⟩, True.intro⟩, True.intro⟩, step189317⟩, True.intro⟩, step189318⟩, True.intro⟩, step189319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189320 : Forces 13 101 12 [1,6,0,4,0,10,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step276911 : Forces 13 101 13 [1,6,11,4,0,10,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step276912 : Forces 13 101 13 [1,6,11,4,12,10,9,0,8,0,2,3] [] Required := by
  refine collision 0 4 4 6 22 ?_
  decide +kernel

theorem step276913 : Forces 13 101 13 [1,6,11,4,0,10,9,12,8,0,2,3] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step276914 : Forces 13 101 13 [1,6,11,4,0,10,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step189321 : Forces 13 101 12 [1,6,11,4,0,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276912⟩, True.intro⟩, True.intro⟩, step276913⟩, True.intro⟩, step276914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276915 : Forces 13 101 13 [1,6,0,4,11,10,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276916 : Forces 13 101 13 [1,6,12,4,11,10,9,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276917 : Forces 13 101 13 [1,6,0,4,11,10,9,12,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step276918 : Forces 13 101 13 [1,6,0,4,11,10,9,0,8,12,2,3] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step189322 : Forces 13 101 12 [1,6,0,4,11,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276917⟩, True.intro⟩, step276918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189323 : Forces 13 101 12 [1,6,0,4,0,10,9,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step189324 : Forces 13 101 12 [1,6,0,4,0,10,9,0,8,11,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step119110 : Forces 13 101 11 [1,6,0,4,0,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step189320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189321⟩, True.intro⟩, step189322⟩, True.intro⟩, True.intro⟩, step189323⟩, True.intro⟩, step189324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189325 : Forces 13 101 12 [1,6,0,4,0,0,9,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189326 : Forces 13 101 12 [1,6,11,4,0,0,9,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step276919 : Forces 13 101 13 [1,6,0,4,11,0,9,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276920 : Forces 13 101 13 [1,6,12,4,11,0,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276921 : Forces 13 101 13 [1,6,0,4,11,12,9,10,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276922 : Forces 13 101 13 [1,6,0,4,11,0,9,10,8,12,2,3] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step189327 : Forces 13 101 12 [1,6,0,4,11,0,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step276919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276920⟩, True.intro⟩, True.intro⟩, step276921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276923 : Forces 13 101 13 [1,6,0,4,0,11,9,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276924 : Forces 13 101 13 [1,6,12,4,0,11,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276925 : Forces 13 101 13 [1,6,0,4,12,11,9,10,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276926 : Forces 13 101 13 [1,6,0,4,0,11,9,10,8,12,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step189328 : Forces 13 101 12 [1,6,0,4,0,11,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step276923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276924⟩, True.intro⟩, step276925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189329 : Forces 13 101 12 [1,6,0,4,0,0,9,10,8,11,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119111 : Forces 13 101 11 [1,6,0,4,0,0,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step189325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189326⟩, True.intro⟩, step189327⟩, step189328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189330 : Forces 13 101 12 [1,6,0,4,0,0,9,0,8,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step189331 : Forces 13 101 12 [1,6,11,4,0,0,9,0,8,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189332 : Forces 13 101 12 [1,6,0,4,11,0,9,0,8,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step189333 : Forces 13 101 12 [1,6,0,4,0,11,9,0,8,10,2,3] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step189334 : Forces 13 101 12 [1,6,0,4,0,0,9,11,8,10,2,3] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step119112 : Forces 13 101 11 [1,6,0,4,0,0,9,0,8,10,2,3] [] Required := by
  refine splitGap ?_ step189330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189331⟩, True.intro⟩, step189332⟩, step189333⟩, True.intro⟩, step189334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64649 : Forces 13 101 10 [1,6,0,4,0,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119108⟩, True.intro⟩, step119109⟩, step119110⟩, True.intro⟩, step119111⟩, True.intro⟩, step119112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119113 : Forces 13 101 11 [1,6,0,4,0,0,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step119114 : Forces 13 101 11 [1,6,10,4,0,0,0,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step189335 : Forces 13 101 12 [1,6,0,4,10,0,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189336 : Forces 13 101 12 [1,6,11,4,10,0,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step276927 : Forces 13 101 13 [1,6,0,4,10,11,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276928 : Forces 13 101 13 [1,6,12,4,10,11,0,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step276929 : Forces 13 101 13 [1,6,0,4,10,11,12,9,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step276930 : Forces 13 101 13 [1,6,0,4,10,11,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189337 : Forces 13 101 12 [1,6,0,4,10,11,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276929⟩, True.intro⟩, True.intro⟩, step276930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276931 : Forces 13 101 13 [1,6,0,4,10,0,11,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276932 : Forces 13 101 13 [1,6,12,4,10,0,11,9,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step361937 : Forces 13 101 14 [1,6,0,4,10,12,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361938 : Forces 13 101 14 [1,6,13,4,10,12,11,9,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step361939 : Forces 13 101 14 [1,6,0,4,10,12,11,9,8,13,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step276933 : Forces 13 101 13 [1,6,0,4,10,12,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step361937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276934 : Forces 13 101 13 [1,6,0,4,10,0,11,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189338 : Forces 13 101 12 [1,6,0,4,10,0,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276932⟩, True.intro⟩, True.intro⟩, step276933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189339 : Forces 13 101 12 [1,6,0,4,10,0,0,9,8,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step119115 : Forces 13 101 11 [1,6,0,4,10,0,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step189335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189336⟩, True.intro⟩, True.intro⟩, step189337⟩, step189338⟩, True.intro⟩, True.intro⟩, step189339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189340 : Forces 13 101 12 [1,6,0,4,0,10,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189341 : Forces 13 101 12 [1,6,11,4,0,10,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step276935 : Forces 13 101 13 [1,6,0,4,11,10,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276936 : Forces 13 101 13 [1,6,12,4,11,10,0,9,8,0,2,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step276937 : Forces 13 101 13 [1,6,0,4,11,10,12,9,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step276938 : Forces 13 101 13 [1,6,0,4,11,10,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189342 : Forces 13 101 12 [1,6,0,4,11,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276937⟩, True.intro⟩, True.intro⟩, step276938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276939 : Forces 13 101 13 [1,6,0,4,0,10,11,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step361940 : Forces 13 101 14 [1,6,12,4,0,10,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step361941 : Forces 13 101 14 [1,6,12,4,13,10,11,9,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step361942 : Forces 13 101 14 [1,6,12,4,0,10,11,9,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step276940 : Forces 13 101 13 [1,6,12,4,0,10,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step361940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361943 : Forces 13 101 14 [1,6,0,4,12,10,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361944 : Forces 13 101 14 [1,6,13,4,12,10,11,9,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step361945 : Forces 13 101 14 [1,6,0,4,12,10,11,9,8,13,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step276941 : Forces 13 101 13 [1,6,0,4,12,10,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step361943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276942 : Forces 13 101 13 [1,6,0,4,0,10,11,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189343 : Forces 13 101 12 [1,6,0,4,0,10,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276940⟩, True.intro⟩, step276941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189344 : Forces 13 101 12 [1,6,0,4,0,10,0,9,8,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119116 : Forces 13 101 11 [1,6,0,4,0,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step189340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189341⟩, True.intro⟩, step189342⟩, True.intro⟩, step189343⟩, True.intro⟩, True.intro⟩, step189344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189345 : Forces 13 101 12 [1,6,0,4,0,0,10,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189346 : Forces 13 101 12 [1,6,11,4,0,0,10,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step276943 : Forces 13 101 13 [1,6,0,4,11,0,10,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276944 : Forces 13 101 13 [1,6,12,4,11,0,10,9,8,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step276945 : Forces 13 101 13 [1,6,0,4,11,12,10,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276946 : Forces 13 101 13 [1,6,0,4,11,0,10,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189347 : Forces 13 101 12 [1,6,0,4,11,0,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276944⟩, True.intro⟩, True.intro⟩, step276945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276947 : Forces 13 101 13 [1,6,0,4,0,11,10,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276948 : Forces 13 101 13 [1,6,12,4,0,11,10,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step276949 : Forces 13 101 13 [1,6,0,4,12,11,10,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276950 : Forces 13 101 13 [1,6,0,4,0,11,10,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189348 : Forces 13 101 12 [1,6,0,4,0,11,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276948⟩, True.intro⟩, step276949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189349 : Forces 13 101 12 [1,6,0,4,0,0,10,9,8,11,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119117 : Forces 13 101 11 [1,6,0,4,0,0,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step189345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189346⟩, True.intro⟩, step189347⟩, step189348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119118 : Forces 13 101 11 [1,6,0,4,0,0,0,9,8,10,2,3] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step64650 : Forces 13 101 10 [1,6,0,4,0,0,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step119113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119114⟩, True.intro⟩, step119115⟩, step119116⟩, step119117⟩, True.intro⟩, True.intro⟩, step119118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64651 : Forces 13 101 10 [1,6,0,4,0,0,0,0,8,9,2,3] [] Required := by
  refine priced 10002 [(417,p 0xba679a314824418820c2),(833,p 0x9a279a314824418820c2),(417,p 0x9a279a294824418820c2),(3750,p 0x2279a294a)] ?_
  decide +kernel

theorem step30499 : Forces 13 101 9 [1,6,0,4,0,0,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64646⟩, True.intro⟩, step64647⟩, step64648⟩, step64649⟩, step64650⟩, True.intro⟩, step64651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30500 : Forces 13 101 9 [1,6,0,4,0,0,0,0,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x1344f34529418c6)] ?_
  decide +kernel

theorem step6716 : Forces 13 101 7 [1,0,6,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(227,p 0xcb2cae9a241481ca3162882),(228,p 0xcb29a689e314814a3122082),(681,p 0xcb29a689a314814a3122082),(228,p 0xcae9a689a314814a3122082),(227,p 0xcaa9a289a314814a3122082),(227,p 0x89e318c)] ?_
  decide +kernel

end Pure13L101
