import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12670 : Forces 13 101 8 [1,3,0,0,0,0,0,2,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step12671 : Forces 13 101 8 [1,3,7,0,0,0,0,2,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step27715 : Forces 13 101 9 [1,3,0,7,0,0,0,2,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step27716 : Forces 13 101 9 [1,3,8,7,0,0,0,2,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step27717 : Forces 13 101 9 [1,3,0,7,8,0,0,2,0,0,6,5] [] Required := by
  refine priced 10000 [(370,p 0x32c9894134c831441882c518828c2),(371,p 0x32c9894134c831439882c518828c2),(370,p 0x32b96941344831439882c518828c2)] ?_
  decide +kernel

theorem step59629 : Forces 13 101 10 [1,3,0,7,0,8,0,2,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59630 : Forces 13 101 10 [1,3,9,7,0,8,0,2,0,0,6,5] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step59631 : Forces 13 101 10 [1,3,0,7,9,8,0,2,0,0,6,5] [] Required := by
  refine priced 9998 [(385,p 0x1964c4a0b94730939441c834618830c2),(256,p 0x1964c4a0992730839441c834618830c2),(256,p 0x1964b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step59632 : Forces 13 101 10 [1,3,0,7,0,8,9,2,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59633 : Forces 13 101 10 [1,3,0,7,0,8,0,2,9,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112065 : Forces 13 101 11 [1,3,0,7,0,8,0,2,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112066 : Forces 13 101 11 [1,3,10,7,0,8,0,2,0,9,6,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step112067 : Forces 13 101 11 [1,3,0,7,10,8,0,2,0,9,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112068 : Forces 13 101 11 [1,3,0,7,0,8,10,2,0,9,6,5] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step112069 : Forces 13 101 11 [1,3,0,7,0,8,0,2,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59634 : Forces 13 101 10 [1,3,0,7,0,8,0,2,0,9,6,5] [] Required := by
  refine splitGap ?_ step112065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112066⟩, True.intro⟩, step112067⟩, True.intro⟩, step112068⟩, True.intro⟩, step112069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27718 : Forces 13 101 9 [1,3,0,7,0,8,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step59629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59630⟩, True.intro⟩, step59631⟩, True.intro⟩, step59632⟩, True.intro⟩, step59633⟩, step59634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27719 : Forces 13 101 9 [1,3,0,7,0,0,8,2,0,0,6,5] [] Required := by
  refine priced 10000 [(83,p 0x32c98940b49c9a2414834618830c2),(667,p 0x32c98940b49c9a241482c518828c2),(500,p 0x194c94a089a294824418820c2),(250,p 0xa528318c)] ?_
  decide +kernel

theorem step27720 : Forces 13 101 9 [1,3,0,7,0,0,0,2,8,0,6,5] [] Required := by
  refine priced 42 [(1,p 0x32629231482a9a239482c518828c2),(2,p 0x3262923148269a239482c518828c2),(1,p 0x3262923148269a231482c518828c2),(1,p 0x32529229482699a294824418820c2)] ?_
  decide +kernel

theorem step59635 : Forces 13 101 10 [1,3,0,7,0,0,0,2,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step59636 : Forces 13 101 10 [1,3,9,7,0,0,0,2,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step59637 : Forces 13 101 10 [1,3,0,7,9,0,0,2,0,8,6,5] [] Required := by
  refine priced 10004 [(870,p 0xc9894154c8314418834518828c2),(217,p 0x4c94a089a318a24418820c2)] ?_
  decide +kernel

theorem step112070 : Forces 13 101 11 [1,3,0,7,0,9,0,2,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112071 : Forces 13 101 11 [1,3,10,7,0,9,0,2,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112072 : Forces 13 101 11 [1,3,0,7,10,9,0,2,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step112073 : Forces 13 101 11 [1,3,0,7,0,9,10,2,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step112074 : Forces 13 101 11 [1,3,0,7,0,9,0,2,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59638 : Forces 13 101 10 [1,3,0,7,0,9,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step112070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112071⟩, True.intro⟩, step112072⟩, True.intro⟩, step112073⟩, True.intro⟩, step112074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59639 : Forces 13 101 10 [1,3,0,7,0,0,9,2,0,8,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59640 : Forces 13 101 10 [1,3,0,7,0,0,0,2,9,8,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27721 : Forces 13 101 9 [1,3,0,7,0,0,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step59635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59636⟩, True.intro⟩, step59637⟩, step59638⟩, step59639⟩, True.intro⟩, step59640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12672 : Forces 13 101 8 [1,3,0,7,0,0,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step27715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27716⟩, True.intro⟩, step27717⟩, step27718⟩, step27719⟩, True.intro⟩, step27720⟩, step27721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27722 : Forces 13 101 9 [1,3,0,0,7,0,0,2,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step27723 : Forces 13 101 9 [1,3,8,0,7,0,0,2,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step27724 : Forces 13 101 9 [1,3,0,8,7,0,0,2,0,0,6,5] [] Required := by
  refine priced 10000 [(370,p 0x32c9894134c831441882c518828c2),(371,p 0x32c9894134c831439882c518828c2),(370,p 0x32b96941344831439882c518828c2)] ?_
  decide +kernel

theorem step59641 : Forces 13 101 10 [1,3,0,0,7,8,0,2,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step59642 : Forces 13 101 10 [1,3,9,0,7,8,0,2,0,0,6,5] [] Required := by
  refine priced 73 [(3,p 0x1964c4a0990730839468c41862083102),(2,p 0x195494a0990730839468a41852082902),(19,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step59643 : Forces 13 101 10 [1,3,0,9,7,8,0,2,0,0,6,5] [] Required := by
  refine priced 9998 [(385,p 0x1964c4a0b94730939441c834618830c2),(256,p 0x1964c4a0992730839441c834618830c2),(256,p 0x1964b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step59644 : Forces 13 101 10 [1,3,0,0,7,8,9,2,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59645 : Forces 13 101 10 [1,3,0,0,7,8,0,2,9,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step59646 : Forces 13 101 10 [1,3,0,0,7,8,0,2,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step27725 : Forces 13 101 9 [1,3,0,0,7,8,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step59641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59642⟩, step59643⟩, True.intro⟩, True.intro⟩, step59644⟩, True.intro⟩, step59645⟩, step59646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59647 : Forces 13 101 10 [1,3,0,0,7,0,8,2,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step59648 : Forces 13 101 10 [1,3,9,0,7,0,8,2,0,0,6,5] [] Required := by
  refine priced 10004 [(938,p 0x195cb4a04a4e4c831468a41852082902),(312,p 0xba64a503c63142108),(313,p 0x2e99294063182108),(937,p 0xb9294863182108),(313,p 0x5494a4318c)] ?_
  decide +kernel

theorem step59649 : Forces 13 101 10 [1,3,0,9,7,0,8,2,0,0,6,5] [] Required := by
  refine priced 9999 [(476,p 0x1964b4a05a4e4c831441882c518828c2),(159,p 0x1964a4a0524e44831441882c518828c2),(317,p 0x1964a4a0524e44831439882c518828c2),(159,p 0x195ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step59650 : Forces 13 101 10 [1,3,0,0,7,9,8,2,0,0,6,5] [] Required := by
  refine priced 4998 [(111,p 0x1964c4a0624e312616929344818840c2),(111,p 0x1964c4a0624e292612929134618830c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step59651 : Forces 13 101 10 [1,3,0,0,7,0,8,2,9,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step267634 : Forces 13 101 13 [1,3,0,0,7,0,8,2,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267635 : Forces 13 101 13 [1,3,12,0,7,0,8,2,0,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step357246 : Forces 13 101 14 [1,3,0,12,7,0,8,2,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408014 : Forces 13 101 15 [1,3,13,12,7,0,8,2,0,9,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408015 : Forces 13 101 15 [1,3,13,12,7,14,8,2,0,9,6,5] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step408016 : Forces 13 101 15 [1,3,13,12,7,0,8,2,14,9,6,5] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step357247 : Forces 13 101 14 [1,3,13,12,7,0,8,2,0,9,6,5] [] Required := by
  refine splitGap ?_ step408014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408015⟩, True.intro⟩, True.intro⟩, step408016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357248 : Forces 13 101 14 [1,3,0,12,7,13,8,2,0,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step357249 : Forces 13 101 14 [1,3,0,12,7,0,8,2,13,9,6,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267636 : Forces 13 101 13 [1,3,0,12,7,0,8,2,0,9,6,5] [] Required := by
  refine splitGap ?_ step357246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357247⟩, True.intro⟩, True.intro⟩, step357248⟩, True.intro⟩, True.intro⟩, step357249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267637 : Forces 13 101 13 [1,3,0,0,7,12,8,2,0,9,6,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step267638 : Forces 13 101 13 [1,3,0,0,7,0,8,2,12,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step179718 : Forces 13 101 12 [1,3,0,0,7,0,8,2,0,9,6,5] [] Required := by
  refine splitGap ?_ step267634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267635⟩, step267636⟩, True.intro⟩, step267637⟩, True.intro⟩, True.intro⟩, step267638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112075 : Forces 13 101 11 [1,3,0,0,7,0,8,2,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step179718
  decide +kernel

theorem step59652 : Forces 13 101 10 [1,3,0,0,7,0,8,2,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step112075
  decide +kernel

theorem step27726 : Forces 13 101 9 [1,3,0,0,7,0,8,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step59647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59648⟩, step59649⟩, True.intro⟩, step59650⟩, True.intro⟩, True.intro⟩, step59651⟩, step59652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27727 : Forces 13 101 9 [1,3,0,0,7,0,0,2,8,0,6,5] [] Required := by
  refine priced 9997 [(345,p 0x32629231482e992628f2c518828c2),(345,p 0x326292314826990628f2c518828c2),(344,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step59653 : Forces 13 101 10 [1,3,0,0,7,0,0,2,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step59654 : Forces 13 101 10 [1,3,9,0,7,0,0,2,0,8,6,5] [] Required := by
  refine priced 9999 [(526,p 0xc9894154c831468a41852082902),(1053,p 0x264a5044f18c5162106),(1053,p 0x99294113463142908)] ?_
  decide +kernel

theorem step59655 : Forces 13 101 10 [1,3,0,9,7,0,0,2,0,8,6,5] [] Required := by
  refine priced 10004 [(870,p 0xc9894154c8314418834518828c2),(217,p 0x4c94a089a318a24418820c2)] ?_
  decide +kernel

theorem step112076 : Forces 13 101 11 [1,3,0,0,7,9,0,2,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112077 : Forces 13 101 11 [1,3,10,0,7,9,0,2,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112078 : Forces 13 101 11 [1,3,0,10,7,9,0,2,0,8,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112079 : Forces 13 101 11 [1,3,0,0,7,9,10,2,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step112080 : Forces 13 101 11 [1,3,0,0,7,9,0,2,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step59656 : Forces 13 101 10 [1,3,0,0,7,9,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step112076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112077⟩, step112078⟩, True.intro⟩, True.intro⟩, step112079⟩, True.intro⟩, step112080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59657 : Forces 13 101 10 [1,3,0,0,7,0,9,2,0,8,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59658 : Forces 13 101 10 [1,3,0,0,7,0,0,2,9,8,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27728 : Forces 13 101 9 [1,3,0,0,7,0,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step59653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59654⟩, step59655⟩, True.intro⟩, step59656⟩, step59657⟩, True.intro⟩, step59658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12673 : Forces 13 101 8 [1,3,0,0,7,0,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step27722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27723⟩, step27724⟩, True.intro⟩, step27725⟩, step27726⟩, True.intro⟩, step27727⟩, step27728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27729 : Forces 13 101 9 [1,3,0,0,0,7,0,2,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27730 : Forces 13 101 9 [1,3,8,0,0,7,0,2,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step59659 : Forces 13 101 10 [1,3,0,8,0,7,0,2,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59660 : Forces 13 101 10 [1,3,9,8,0,7,0,2,0,0,6,5] [] Required := by
  refine priced 10001 [(411,p 0x1964c4a0a92731118a40c51852882942),(222,p 0x1964c4a0992731118a40c51852882942),(126,p 0x1964b4a0990731118a40a51852882942),(159,p 0x195ca4a0990731114a40a51852882942),(601,p 0xca64a50448398314a),(32,p 0x32992940839c294a),(31,p 0xa92948839c294a)] ?_
  decide +kernel

theorem step59661 : Forces 13 101 10 [1,3,0,8,9,7,0,2,0,0,6,5] [] Required := by
  refine priced 9998 [(385,p 0x1964c4a0b94730939441c834618830c2),(256,p 0x1964c4a0992730839441c834618830c2),(256,p 0x1964b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step59662 : Forces 13 101 10 [1,3,0,8,0,7,9,2,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59663 : Forces 13 101 10 [1,3,0,8,0,7,0,2,9,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112081 : Forces 13 101 11 [1,3,0,8,0,7,0,2,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112082 : Forces 13 101 11 [1,3,10,8,0,7,0,2,0,9,6,5] [] Required := by
  refine priced 9999 [(235,p 0x64c4a0990730d18a40c51852882942),(353,p 0xc98941320e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step112083 : Forces 13 101 11 [1,3,0,8,10,7,0,2,0,9,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step357250 : Forces 13 101 14 [1,3,0,8,0,7,10,2,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357251 : Forces 13 101 14 [1,3,13,8,0,7,10,2,0,9,6,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step357252 : Forces 13 101 14 [1,3,0,8,13,7,10,2,0,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step357253 : Forces 13 101 14 [1,3,0,8,0,7,10,2,13,9,6,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267639 : Forces 13 101 13 [1,3,0,8,0,7,10,2,0,9,6,5] [] Required := by
  refine splitGap ?_ step357250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357251⟩, True.intro⟩, step357252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179719 : Forces 13 101 12 [1,3,0,8,0,7,10,2,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step267639
  decide +kernel

theorem step112084 : Forces 13 101 11 [1,3,0,8,0,7,10,2,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step179719
  decide +kernel

theorem step112085 : Forces 13 101 11 [1,3,0,8,0,7,0,2,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59664 : Forces 13 101 10 [1,3,0,8,0,7,0,2,0,9,6,5] [] Required := by
  refine splitGap ?_ step112081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112082⟩, True.intro⟩, step112083⟩, True.intro⟩, step112084⟩, True.intro⟩, step112085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27731 : Forces 13 101 9 [1,3,0,8,0,7,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step59659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59660⟩, True.intro⟩, step59661⟩, True.intro⟩, step59662⟩, True.intro⟩, step59663⟩, step59664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59665 : Forces 13 101 10 [1,3,0,0,8,7,0,2,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step59666 : Forces 13 101 10 [1,3,9,0,8,7,0,2,0,0,6,5] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0a92730839468c41862083102),(294,p 0x32992941120e6162106),(294,p 0xca64a504473982908),(295,p 0xba64a504473982908),(882,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step59667 : Forces 13 101 10 [1,3,0,9,8,7,0,2,0,0,6,5] [] Required := by
  refine priced 9998 [(385,p 0x1964c4a0b94730939441c834618830c2),(256,p 0x1964c4a0992730839441c834618830c2),(256,p 0x1964b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step59668 : Forces 13 101 10 [1,3,0,0,8,7,9,2,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59669 : Forces 13 101 10 [1,3,0,0,8,7,0,2,9,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step59670 : Forces 13 101 10 [1,3,0,0,8,7,0,2,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step27732 : Forces 13 101 9 [1,3,0,0,8,7,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step59665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59666⟩, step59667⟩, True.intro⟩, True.intro⟩, step59668⟩, True.intro⟩, step59669⟩, step59670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27733 : Forces 13 101 9 [1,3,0,0,0,7,8,2,0,0,6,5] [] Required := by
  refine priced 9999 [(217,p 0x32c98940c49c524c4512c518828c2),(725,p 0x32a94940949c4a4c44d24418820c2),(145,p 0x1954a4a04a4e34b24418820c2),(942,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step27734 : Forces 13 101 9 [1,3,0,0,0,7,0,2,8,0,6,5] [] Required := by
  refine priced 68 [(3,p 0x32629231482a49cc44f2c518828c2),(1,p 0x32629231482a49cc44d2c518828c2),(3,p 0x32629231482649cc44d2c518828c2),(1,p 0x294a2641cc3491c318818c2)] ?_
  decide +kernel

theorem step59671 : Forces 13 101 10 [1,3,0,0,0,7,0,2,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59672 : Forces 13 101 10 [1,3,9,0,0,7,0,2,0,8,6,5] [] Required := by
  refine priced 10003 [(323,p 0xc98941320e62268c41852082902),(430,p 0xb94941120e61a58841842082102),(537,p 0x992941120e61a58841842082102),(1936,p 0x264a5020e71a2108)] ?_
  decide +kernel

theorem step112086 : Forces 13 101 11 [1,3,0,9,0,7,0,2,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112087 : Forces 13 101 11 [1,3,10,9,0,7,0,2,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step112088 : Forces 13 101 11 [1,3,0,9,10,7,0,2,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step112089 : Forces 13 101 11 [1,3,0,9,0,7,10,2,0,8,6,5] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step112090 : Forces 13 101 11 [1,3,0,9,0,7,0,2,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59673 : Forces 13 101 10 [1,3,0,9,0,7,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step112086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112087⟩, True.intro⟩, step112088⟩, True.intro⟩, step112089⟩, True.intro⟩, step112090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112091 : Forces 13 101 11 [1,3,0,0,9,7,0,2,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112092 : Forces 13 101 11 [1,3,10,0,9,7,0,2,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step112093 : Forces 13 101 11 [1,3,0,10,9,7,0,2,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step112094 : Forces 13 101 11 [1,3,0,0,9,7,10,2,0,8,6,5] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step112095 : Forces 13 101 11 [1,3,0,0,9,7,0,2,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step59674 : Forces 13 101 10 [1,3,0,0,9,7,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step112091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112092⟩, step112093⟩, True.intro⟩, True.intro⟩, step112094⟩, True.intro⟩, step112095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59675 : Forces 13 101 10 [1,3,0,0,0,7,9,2,0,8,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59676 : Forces 13 101 10 [1,3,0,0,0,7,0,2,9,8,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27735 : Forces 13 101 9 [1,3,0,0,0,7,0,2,0,8,6,5] [] Required := by
  refine splitGap ?_ step59671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59672⟩, step59673⟩, step59674⟩, True.intro⟩, step59675⟩, True.intro⟩, step59676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12674 : Forces 13 101 8 [1,3,0,0,0,7,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step27729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27730⟩, step27731⟩, step27732⟩, True.intro⟩, step27733⟩, True.intro⟩, step27734⟩, step27735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27736 : Forces 13 101 9 [1,3,0,0,0,0,7,2,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step27737 : Forces 13 101 9 [1,3,8,0,0,0,7,2,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step27738 : Forces 13 101 9 [1,3,0,8,0,0,7,2,0,0,6,5] [] Required := by
  refine priced 9997 [(714,p 0x32c98940b49c9a2414834518828c2),(159,p 0x32a94940949c89a294824418820c2),(317,p 0x194c94a089a294824418820c2),(239,p 0xa528318c)] ?_
  decide +kernel

theorem step112096 : Forces 13 101 11 [1,3,0,0,8,0,7,2,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step112097 : Forces 13 101 11 [1,3,10,0,8,0,7,2,0,0,6,5] [] Required := by
  refine priced 8 [(1,p 0x195494a04a4e44831458a41842082102),(2,p 0x2e99294063182108)] ?_
  decide +kernel

theorem step112098 : Forces 13 101 11 [1,3,0,10,8,0,7,2,0,0,6,5] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a05a4e4c831441882c518828c2),(667,p 0x195cb4a0524e4c831441882c518828c2),(1000,p 0xa52818c6)] ?_
  decide +kernel

theorem step112099 : Forces 13 101 11 [1,3,0,0,8,10,7,2,0,0,6,5] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112100 : Forces 13 101 11 [1,3,0,0,8,0,7,2,10,0,6,5] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step112101 : Forces 13 101 11 [1,3,0,0,8,0,7,2,0,10,6,5] [] Required := by
  refine priced 40 [(3,p 0xc98940b49c99062912c518828c2),(2,p 0x4c94a088c628b1c318818c2),(2,p 0xc63091c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step59677 : Forces 13 101 10 [1,3,0,0,8,0,7,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step112096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112097⟩, step112098⟩, True.intro⟩, step112099⟩, True.intro⟩, True.intro⟩, step112100⟩, step112101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27739 : Forces 13 101 9 [1,3,0,0,8,0,7,2,0,0,6,5] [] Required := by
  refine advance 6 8 ?_ step59677
  decide +kernel

theorem step27740 : Forces 13 101 9 [1,3,0,0,0,8,7,2,0,0,6,5] [] Required := by
  refine priced 9999 [(217,p 0x32c98940c49c524c4512c518828c2),(725,p 0x32a94940949c4a4c44d24418820c2),(145,p 0x1954a4a04a4e34b24418820c2),(942,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step27741 : Forces 13 101 9 [1,3,0,0,0,0,7,2,8,0,6,5] [] Required := by
  refine priced 10002 [(526,p 0x326292314818a3954d12c518828c2),(176,p 0x326292314818a39344f2c518828c2),(175,p 0x14a50f2cb24318818c2),(702,p 0x14a50f2cb1c318818c2),(175,p 0x14a50f2c91c318818c2),(351,p 0x1218c6)] ?_
  decide +kernel

theorem step27742 : Forces 13 101 9 [1,3,0,0,0,0,7,2,0,8,6,5] [] Required := by
  refine priced 9999 [(256,p 0x1931281693954512c518828c2),(513,p 0x19312816939344d2c518828c2),(257,p 0x99294112c91c318818c2),(2307,p 0x1a59218c6)] ?_
  decide +kernel

theorem step12675 : Forces 13 101 8 [1,3,0,0,0,0,7,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step27736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27737⟩, step27738⟩, step27739⟩, step27740⟩, True.intro⟩, True.intro⟩, step27741⟩, step27742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12676 : Forces 13 101 8 [1,3,0,0,0,0,0,2,7,0,6,5] [] Required := by
  refine priced 10000 [(170,p 0x64c52462906554d134618830c2),(228,p 0x64c524629055344f2c518828c2),(341,p 0x64c524629055344d2c518828c2),(227,p 0x64c52462904d344d2c518828c2),(57,p 0x52944d12c924418820c2)] ?_
  decide +kernel

theorem step27743 : Forces 13 101 9 [1,3,0,0,0,0,0,2,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step27744 : Forces 13 101 9 [1,3,8,0,0,0,0,2,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step59678 : Forces 13 101 10 [1,3,0,8,0,0,0,2,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step59679 : Forces 13 101 10 [1,3,9,8,0,0,0,2,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step59680 : Forces 13 101 10 [1,3,0,8,9,0,0,2,0,7,6,5] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step112102 : Forces 13 101 11 [1,3,0,8,0,9,0,2,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112103 : Forces 13 101 11 [1,3,10,8,0,9,0,2,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step112104 : Forces 13 101 11 [1,3,0,8,10,9,0,2,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step408017 : Forces 13 101 15 [1,3,0,8,0,9,10,2,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408018 : Forces 13 101 15 [1,3,14,8,0,9,10,2,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step433800 : Forces 13 101 16 [1,3,0,8,14,9,10,2,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433801 : Forces 13 101 16 [1,3,15,8,14,9,10,2,0,7,6,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step433802 : Forces 13 101 16 [1,3,0,8,14,9,10,2,15,7,6,5] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step408019 : Forces 13 101 15 [1,3,0,8,14,9,10,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step433800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408020 : Forces 13 101 15 [1,3,0,8,0,9,10,2,14,7,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step357254 : Forces 13 101 14 [1,3,0,8,0,9,10,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step408017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408018⟩, True.intro⟩, step408019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267640 : Forces 13 101 13 [1,3,0,8,0,9,10,2,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step357254
  decide +kernel

theorem step179720 : Forces 13 101 12 [1,3,0,8,0,9,10,2,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step267640
  decide +kernel

theorem step112105 : Forces 13 101 11 [1,3,0,8,0,9,10,2,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step179720
  decide +kernel

theorem step112106 : Forces 13 101 11 [1,3,0,8,0,9,0,2,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59681 : Forces 13 101 10 [1,3,0,8,0,9,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step112102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112103⟩, True.intro⟩, step112104⟩, True.intro⟩, step112105⟩, True.intro⟩, step112106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59682 : Forces 13 101 10 [1,3,0,8,0,0,9,2,0,7,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59683 : Forces 13 101 10 [1,3,0,8,0,0,0,2,9,7,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27745 : Forces 13 101 9 [1,3,0,8,0,0,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step59678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59679⟩, True.intro⟩, step59680⟩, step59681⟩, step59682⟩, True.intro⟩, step59683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59684 : Forces 13 101 10 [1,3,0,0,8,0,0,2,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step59685 : Forces 13 101 10 [1,3,9,0,8,0,0,2,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step59686 : Forces 13 101 10 [1,3,0,9,8,0,0,2,0,7,6,5] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step112107 : Forces 13 101 11 [1,3,0,0,8,9,0,2,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112108 : Forces 13 101 11 [1,3,10,0,8,9,0,2,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step112109 : Forces 13 101 11 [1,3,0,10,8,9,0,2,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step112110 : Forces 13 101 11 [1,3,0,0,8,9,10,2,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step112111 : Forces 13 101 11 [1,3,0,0,8,9,0,2,10,7,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step59687 : Forces 13 101 10 [1,3,0,0,8,9,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step112107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112108⟩, step112109⟩, True.intro⟩, True.intro⟩, step112110⟩, True.intro⟩, step112111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59688 : Forces 13 101 10 [1,3,0,0,8,0,9,2,0,7,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59689 : Forces 13 101 10 [1,3,0,0,8,0,0,2,9,7,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27746 : Forces 13 101 9 [1,3,0,0,8,0,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step59684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59685⟩, step59686⟩, True.intro⟩, step59687⟩, step59688⟩, True.intro⟩, step59689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59690 : Forces 13 101 10 [1,3,0,0,0,8,0,2,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59691 : Forces 13 101 10 [1,3,9,0,0,8,0,2,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step112112 : Forces 13 101 11 [1,3,0,9,0,8,0,2,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112113 : Forces 13 101 11 [1,3,10,9,0,8,0,2,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step112114 : Forces 13 101 11 [1,3,0,9,10,8,0,2,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112115 : Forces 13 101 11 [1,3,0,9,0,8,10,2,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step112116 : Forces 13 101 11 [1,3,0,9,0,8,0,2,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59692 : Forces 13 101 10 [1,3,0,9,0,8,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step112112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112113⟩, True.intro⟩, step112114⟩, True.intro⟩, step112115⟩, True.intro⟩, step112116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112117 : Forces 13 101 11 [1,3,0,0,9,8,0,2,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112118 : Forces 13 101 11 [1,3,10,0,9,8,0,2,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step267641 : Forces 13 101 13 [1,3,0,10,9,8,0,2,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267642 : Forces 13 101 13 [1,3,12,10,9,8,0,2,0,7,6,5] [] Required := by
  refine priced 9999 [(1111,p 0x32525044839839ca),(1111,p 0x1525282241cc)] ?_
  decide +kernel

theorem step433803 : Forces 13 101 16 [1,3,0,10,9,8,12,2,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433804 : Forces 13 101 16 [1,3,15,10,9,8,12,2,0,7,6,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step433805 : Forces 13 101 16 [1,3,0,10,9,8,12,2,15,7,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step408021 : Forces 13 101 15 [1,3,0,10,9,8,12,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step433803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357255 : Forces 13 101 14 [1,3,0,10,9,8,12,2,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step408021
  decide +kernel

theorem step267643 : Forces 13 101 13 [1,3,0,10,9,8,12,2,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step357255
  decide +kernel

theorem step267644 : Forces 13 101 13 [1,3,0,10,9,8,0,2,12,7,6,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step179721 : Forces 13 101 12 [1,3,0,10,9,8,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step267641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267643⟩, True.intro⟩, step267644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112119 : Forces 13 101 11 [1,3,0,10,9,8,0,2,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step179721
  decide +kernel

theorem step112120 : Forces 13 101 11 [1,3,0,0,9,8,10,2,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step112121 : Forces 13 101 11 [1,3,0,0,9,8,0,2,10,7,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step59693 : Forces 13 101 10 [1,3,0,0,9,8,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step112117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112118⟩, step112119⟩, True.intro⟩, True.intro⟩, step112120⟩, True.intro⟩, step112121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59694 : Forces 13 101 10 [1,3,0,0,0,8,9,2,0,7,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59695 : Forces 13 101 10 [1,3,0,0,0,8,0,2,9,7,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27747 : Forces 13 101 9 [1,3,0,0,0,8,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step59690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59691⟩, step59692⟩, step59693⟩, True.intro⟩, step59694⟩, True.intro⟩, step59695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27748 : Forces 13 101 9 [1,3,0,0,0,0,8,2,0,7,6,5] [] Required := by
  refine priced 9999 [(256,p 0x1931281693954512c518828c2),(513,p 0x19312816939344d2c518828c2),(257,p 0x99294112c91c318818c2),(2307,p 0x1a59218c6)] ?_
  decide +kernel

theorem step27749 : Forces 13 101 9 [1,3,0,0,0,0,0,2,8,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step12677 : Forces 13 101 8 [1,3,0,0,0,0,0,2,0,7,6,5] [] Required := by
  refine splitGap ?_ step27743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27744⟩, step27745⟩, step27746⟩, step27747⟩, step27748⟩, True.intro⟩, step27749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5748 : Forces 13 101 7 [1,3,0,0,0,0,0,2,0,0,6,5] [] Required := by
  refine splitGap ?_ step12670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12671⟩, step12672⟩, step12673⟩, step12674⟩, step12675⟩, True.intro⟩, step12676⟩, step12677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138 : Forces 13 101 4 [1,0,3,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10002 [(411,p 0xcb2cb2625055344d1883162882),(222,p 0xcb2cb262504d344d1883162882),(126,p 0xcb2cb25a504d144d1483162882),(159,p 0xcb2cae52504d144b1483162882),(601,p 0xcb2ca64a5045134910830e1882),(32,p 0xcb2ca64a5044d2c910830e1882),(31,p 0x32caa4a5244d14a50e1882),(665,p 0x325ad6)] ?_
  decide +kernel

theorem step139 : Forces 13 101 4 [1,0,0,3,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10000 [(615,p 0xcb2cb262505d34482906962882),(154,p 0xcb2cb25a504d13462905922082),(462,p 0xcb2caa4a504513462904922082),(154,p 0xcb2529418c60a1082),(153,p 0x19316b0a1082),(385,p 0x192d6b0a1082),(539,p 0x325ad6)] ?_
  decide +kernel

end Pure13L101
