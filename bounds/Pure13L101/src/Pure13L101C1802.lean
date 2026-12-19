import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19912 : Forces 13 101 8 [2,1,0,0,6,0,0,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step19913 : Forces 13 101 8 [2,1,7,0,6,0,0,5,0,0,0,4] [] Required := by
  refine priced 10001 [(571,p 0xcb2c9894154c831468c41862082902),(96,p 0xcb2c98941344831468a41852082902),(190,p 0xcb2b94941344831468a41852082902),(572,p 0xcb299294113c63142908),(571,p 0x655252922318c)] ?_
  decide +kernel

theorem step19914 : Forces 13 101 8 [2,1,0,7,6,0,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step44920 : Forces 13 101 9 [2,1,0,0,6,7,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44921 : Forces 13 101 9 [2,1,8,0,6,7,0,5,0,0,0,4] [] Required := by
  refine priced 9998 [(175,p 0x65964c4a0a94730939478c41862083102),(439,p 0x65964c4a0a94730939468c41862083102),(175,p 0x65964a4a0992730839468c41862083102),(307,p 0xcaa992940739c2108),(44,p 0xc94a50739c2108),(1316,p 0x64a52839ce),(351,p 0x325294)] ?_
  decide +kernel

theorem step44922 : Forces 13 101 9 [2,1,0,8,6,7,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44923 : Forces 13 101 9 [2,1,0,0,6,7,8,5,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step44924 : Forces 13 101 9 [2,1,0,0,6,7,0,5,8,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step92597 : Forces 13 101 10 [2,1,0,0,6,7,0,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92598 : Forces 13 101 10 [2,1,9,0,6,7,0,5,0,8,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step92599 : Forces 13 101 10 [2,1,0,9,6,7,0,5,0,8,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92600 : Forces 13 101 10 [2,1,0,0,6,7,9,5,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92601 : Forces 13 101 10 [2,1,0,0,6,7,0,5,9,8,0,4] [] Required := by
  refine priced 42 [(3,p 0x3262d4316918b41728e612728f34618830c2),(1,p 0x64c5a888e730b1c318818c2),(1,p 0xc96b5091c318818c2)] ?_
  decide +kernel

theorem step92602 : Forces 13 101 10 [2,1,0,0,6,7,0,5,0,8,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44925 : Forces 13 101 9 [2,1,0,0,6,7,0,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step92597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92598⟩, step92599⟩, True.intro⟩, True.intro⟩, step92600⟩, True.intro⟩, step92601⟩, True.intro⟩, step92602⟩, True.intro⟩
  decide +kernel

theorem step92603 : Forces 13 101 10 [2,1,0,0,6,7,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92604 : Forces 13 101 10 [2,1,9,0,6,7,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92605 : Forces 13 101 10 [2,1,0,9,6,7,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92606 : Forces 13 101 10 [2,1,0,0,6,7,9,5,0,0,8,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92607 : Forces 13 101 10 [2,1,0,0,6,7,0,5,9,0,8,4] [] Required := by
  refine priced 9999 [(256,p 0x19314918a41728e612729134618830c2),(513,p 0x19314918a41528e612728d34618830c2),(257,p 0x64a52488e73091c318818c2)] ?_
  decide +kernel

theorem step155752 : Forces 13 101 11 [2,1,0,0,6,7,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155753 : Forces 13 101 11 [2,1,10,0,6,7,0,5,0,9,8,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step155754 : Forces 13 101 11 [2,1,0,10,6,7,0,5,0,9,8,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155755 : Forces 13 101 11 [2,1,0,0,6,7,10,5,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155756 : Forces 13 101 11 [2,1,0,0,6,7,0,5,10,9,8,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step92608 : Forces 13 101 10 [2,1,0,0,6,7,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step155752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155753⟩, step155754⟩, True.intro⟩, True.intro⟩, step155755⟩, True.intro⟩, step155756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44926 : Forces 13 101 9 [2,1,0,0,6,7,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step92603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92604⟩, step92605⟩, True.intro⟩, True.intro⟩, step92606⟩, True.intro⟩, step92607⟩, step92608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19915 : Forces 13 101 8 [2,1,0,0,6,7,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44921⟩, step44922⟩, True.intro⟩, True.intro⟩, step44923⟩, True.intro⟩, step44924⟩, step44925⟩, step44926⟩, True.intro⟩
  decide +kernel

theorem step44927 : Forces 13 101 9 [2,1,0,0,6,0,7,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step44928 : Forces 13 101 9 [2,1,8,0,6,0,7,5,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x65964a4a0524e4c831468a41852082902),(1,p 0x5ca528318c)] ?_
  decide +kernel

theorem step44929 : Forces 13 101 9 [2,1,0,8,6,0,7,5,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44930 : Forces 13 101 9 [2,1,0,0,6,8,7,5,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44931 : Forces 13 101 9 [2,1,0,0,6,0,7,5,8,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step92609 : Forces 13 101 10 [2,1,0,0,6,0,7,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92610 : Forces 13 101 10 [2,1,9,0,6,0,7,5,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92611 : Forces 13 101 10 [2,1,0,9,6,0,7,5,0,8,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92612 : Forces 13 101 10 [2,1,0,0,6,9,7,5,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92613 : Forces 13 101 10 [2,1,0,0,6,0,7,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155757 : Forces 13 101 11 [2,1,0,0,6,0,7,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155758 : Forces 13 101 11 [2,1,10,0,6,0,7,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155759 : Forces 13 101 11 [2,1,0,10,6,0,7,5,0,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155760 : Forces 13 101 11 [2,1,0,0,6,10,7,5,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155761 : Forces 13 101 11 [2,1,0,0,6,0,7,5,10,8,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92614 : Forces 13 101 10 [2,1,0,0,6,0,7,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step155757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155758⟩, step155759⟩, True.intro⟩, step155760⟩, True.intro⟩, True.intro⟩, step155761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44932 : Forces 13 101 9 [2,1,0,0,6,0,7,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step92609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92610⟩, step92611⟩, True.intro⟩, step92612⟩, True.intro⟩, True.intro⟩, step92613⟩, True.intro⟩, step92614⟩, True.intro⟩
  decide +kernel

theorem step44933 : Forces 13 101 9 [2,1,0,0,6,0,7,5,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step19916 : Forces 13 101 8 [2,1,0,0,6,0,7,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44928⟩, step44929⟩, True.intro⟩, step44930⟩, True.intro⟩, True.intro⟩, step44931⟩, step44932⟩, step44933⟩, True.intro⟩
  decide +kernel

theorem step19917 : Forces 13 101 8 [2,1,0,0,6,0,0,5,7,0,0,4] [] Required := by
  refine priced 204 [(3,p 0xcb2629231482ea92628f34618830c2),(4,p 0xcb2629231482ea92628d34618830c2),(3,p 0xcb2629231482a992628d34618830c2),(9,p 0xcb2629231482a990628d2c518828c2),(1,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step44934 : Forces 13 101 9 [2,1,0,0,6,0,0,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44935 : Forces 13 101 9 [2,1,8,0,6,0,0,5,0,7,0,4] [] Required := by
  refine priced 10003 [(625,p 0x64c5a8c9894154c831468a41852082902),(417,p 0x64c5a8b94941344831468a41852082902),(625,p 0x192d6a12948f3463142108),(833,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step44936 : Forces 13 101 9 [2,1,0,8,6,0,0,5,0,7,0,4] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8c9894134c831441882c518828c2),(371,p 0x64c5a8c9894134c831439882c518828c2),(370,p 0x64c5a8c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step92615 : Forces 13 101 10 [2,1,0,0,6,8,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92616 : Forces 13 101 10 [2,1,9,0,6,8,0,5,0,7,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step92617 : Forces 13 101 10 [2,1,0,9,6,8,0,5,0,7,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92618 : Forces 13 101 10 [2,1,0,0,6,8,9,5,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step92619 : Forces 13 101 10 [2,1,0,0,6,8,0,5,9,7,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step155762 : Forces 13 101 11 [2,1,0,0,6,8,0,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155763 : Forces 13 101 11 [2,1,10,0,6,8,0,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155764 : Forces 13 101 11 [2,1,0,10,6,8,0,5,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step155765 : Forces 13 101 11 [2,1,0,0,6,8,10,5,0,7,9,4] [] Required := by
  refine priced 10006 [(139,p 0x64c4a0624e292612929134618830c2),(417,p 0x326250292712931134618830c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step155766 : Forces 13 101 11 [2,1,0,0,6,8,0,5,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step92620 : Forces 13 101 10 [2,1,0,0,6,8,0,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step155762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155763⟩, step155764⟩, True.intro⟩, True.intro⟩, step155765⟩, True.intro⟩, step155766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44937 : Forces 13 101 9 [2,1,0,0,6,8,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step92615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92616⟩, step92617⟩, True.intro⟩, True.intro⟩, step92618⟩, True.intro⟩, step92619⟩, True.intro⟩, step92620⟩, True.intro⟩
  decide +kernel

theorem step92621 : Forces 13 101 10 [2,1,0,0,6,0,8,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92622 : Forces 13 101 10 [2,1,9,0,6,0,8,5,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92623 : Forces 13 101 10 [2,1,0,9,6,0,8,5,0,7,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92624 : Forces 13 101 10 [2,1,0,0,6,9,8,5,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92625 : Forces 13 101 10 [2,1,0,0,6,0,8,5,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step92626 : Forces 13 101 10 [2,1,0,0,6,0,8,5,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44938 : Forces 13 101 9 [2,1,0,0,6,0,8,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step92621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92622⟩, step92623⟩, True.intro⟩, step92624⟩, True.intro⟩, True.intro⟩, step92625⟩, True.intro⟩, step92626⟩, True.intro⟩
  decide +kernel

theorem step44939 : Forces 13 101 9 [2,1,0,0,6,0,0,5,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step92627 : Forces 13 101 10 [2,1,0,0,6,0,0,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step92628 : Forces 13 101 10 [2,1,9,0,6,0,0,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92629 : Forces 13 101 10 [2,1,0,9,6,0,0,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step92630 : Forces 13 101 10 [2,1,0,0,6,9,0,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155767 : Forces 13 101 11 [2,1,0,0,6,0,9,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155768 : Forces 13 101 11 [2,1,10,0,6,0,9,5,0,7,8,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0524e44831478a41852082902),(4,p 0x2a4a503c63142908),(1,p 0x4a523463142908),(3,p 0x63182108)] ?_
  decide +kernel

theorem step155769 : Forces 13 101 11 [2,1,0,10,6,0,9,5,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155770 : Forces 13 101 11 [2,1,0,0,6,10,9,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155771 : Forces 13 101 11 [2,1,0,0,6,0,9,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92631 : Forces 13 101 10 [2,1,0,0,6,0,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step155767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155768⟩, step155769⟩, True.intro⟩, step155770⟩, True.intro⟩, True.intro⟩, step155771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92632 : Forces 13 101 10 [2,1,0,0,6,0,0,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step44940 : Forces 13 101 9 [2,1,0,0,6,0,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step92627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92628⟩, step92629⟩, True.intro⟩, step92630⟩, step92631⟩, True.intro⟩, step92632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19918 : Forces 13 101 8 [2,1,0,0,6,0,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step44934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44935⟩, step44936⟩, True.intro⟩, step44937⟩, step44938⟩, True.intro⟩, step44939⟩, True.intro⟩, step44940⟩, True.intro⟩
  decide +kernel

theorem step44941 : Forces 13 101 9 [2,1,0,0,6,0,0,5,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44942 : Forces 13 101 9 [2,1,8,0,6,0,0,5,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44943 : Forces 13 101 9 [2,1,0,8,6,0,0,5,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step92633 : Forces 13 101 10 [2,1,0,0,6,8,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92634 : Forces 13 101 10 [2,1,9,0,6,8,0,5,0,0,7,4] [] Required := by
  refine priced 10005 [(556,p 0x1964b4a0992730839478c41862083102),(1111,p 0xaa64a504473982108),(1666,p 0xa92948739c2108),(1111,p 0x2a4a52),(1667,p 0x5294)] ?_
  decide +kernel

theorem step92635 : Forces 13 101 10 [2,1,0,9,6,8,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92636 : Forces 13 101 10 [2,1,0,0,6,8,9,5,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step92637 : Forces 13 101 10 [2,1,0,0,6,8,0,5,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step155772 : Forces 13 101 11 [2,1,0,0,6,8,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155773 : Forces 13 101 11 [2,1,10,0,6,8,0,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155774 : Forces 13 101 11 [2,1,0,10,6,8,0,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step155775 : Forces 13 101 11 [2,1,0,0,6,8,10,5,0,9,7,4] [] Required := by
  refine priced 10006 [(556,p 0x64c4a05a4e292612929134618830c2),(1111,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step155776 : Forces 13 101 11 [2,1,0,0,6,8,0,5,10,9,7,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step92638 : Forces 13 101 10 [2,1,0,0,6,8,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155773⟩, step155774⟩, True.intro⟩, True.intro⟩, step155775⟩, True.intro⟩, step155776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44944 : Forces 13 101 9 [2,1,0,0,6,8,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92634⟩, step92635⟩, True.intro⟩, True.intro⟩, step92636⟩, True.intro⟩, step92637⟩, step92638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92639 : Forces 13 101 10 [2,1,0,0,6,0,8,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92640 : Forces 13 101 10 [2,1,9,0,6,0,8,5,0,0,7,4] [] Required := by
  refine priced 8 [(1,p 0x1954a4a04a4e44831458a41852082102),(1,p 0xa9294863182108),(1,p 0x5494a4318c),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step92641 : Forces 13 101 10 [2,1,0,9,6,0,8,5,0,0,7,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step92642 : Forces 13 101 10 [2,1,0,0,6,9,8,5,0,0,7,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92643 : Forces 13 101 10 [2,1,0,0,6,0,8,5,9,0,7,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step155777 : Forces 13 101 11 [2,1,0,0,6,0,8,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155778 : Forces 13 101 11 [2,1,10,0,6,0,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155779 : Forces 13 101 11 [2,1,0,10,6,0,8,5,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step155780 : Forces 13 101 11 [2,1,0,0,6,10,8,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step155781 : Forces 13 101 11 [2,1,0,0,6,0,8,5,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92644 : Forces 13 101 10 [2,1,0,0,6,0,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155778⟩, step155779⟩, True.intro⟩, step155780⟩, True.intro⟩, True.intro⟩, step155781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44945 : Forces 13 101 9 [2,1,0,0,6,0,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92640⟩, step92641⟩, True.intro⟩, step92642⟩, True.intro⟩, True.intro⟩, step92643⟩, step92644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44946 : Forces 13 101 9 [2,1,0,0,6,0,0,5,8,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step92645 : Forces 13 101 10 [2,1,0,0,6,0,0,5,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step92646 : Forces 13 101 10 [2,1,9,0,6,0,0,5,0,8,7,4] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step92647 : Forces 13 101 10 [2,1,0,9,6,0,0,5,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step92648 : Forces 13 101 10 [2,1,0,0,6,9,0,5,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155782 : Forces 13 101 11 [2,1,0,0,6,0,9,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155783 : Forces 13 101 11 [2,1,10,0,6,0,9,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333080 : Forces 13 101 13 [2,1,0,10,6,0,9,5,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333081 : Forces 13 101 13 [2,1,12,10,6,0,9,5,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step395893 : Forces 13 101 14 [2,1,0,10,6,12,9,5,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395894 : Forces 13 101 14 [2,1,13,10,6,12,9,5,0,8,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step395895 : Forces 13 101 14 [2,1,0,10,6,12,9,5,13,8,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step333082 : Forces 13 101 13 [2,1,0,10,6,12,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step395893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333083 : Forces 13 101 13 [2,1,0,10,6,0,9,5,12,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237655 : Forces 13 101 12 [2,1,0,10,6,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step333080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333081⟩, True.intro⟩, True.intro⟩, step333082⟩, True.intro⟩, True.intro⟩, step333083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155784 : Forces 13 101 11 [2,1,0,10,6,0,9,5,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step237655
  decide +kernel

theorem step155785 : Forces 13 101 11 [2,1,0,0,6,10,9,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step155786 : Forces 13 101 11 [2,1,0,0,6,0,9,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92649 : Forces 13 101 10 [2,1,0,0,6,0,9,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step155782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155783⟩, step155784⟩, True.intro⟩, step155785⟩, True.intro⟩, True.intro⟩, step155786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92650 : Forces 13 101 10 [2,1,0,0,6,0,0,5,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step44947 : Forces 13 101 9 [2,1,0,0,6,0,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step92645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92646⟩, step92647⟩, True.intro⟩, step92648⟩, step92649⟩, True.intro⟩, step92650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19919 : Forces 13 101 8 [2,1,0,0,6,0,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step44941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44942⟩, step44943⟩, True.intro⟩, step44944⟩, step44945⟩, True.intro⟩, step44946⟩, step44947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9014 : Forces 13 101 7 [2,1,0,0,6,0,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step19912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19913⟩, step19914⟩, True.intro⟩, step19915⟩, step19916⟩, True.intro⟩, step19917⟩, step19918⟩, step19919⟩, True.intro⟩
  decide +kernel

end Pure13L101
