import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10389 : Forces 13 101 8 [1,2,0,0,6,0,0,4,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step10390 : Forces 13 101 8 [1,2,7,0,6,0,0,4,0,0,0,5] [] Required := by
  refine priced 10003 [(417,p 0xcb2c98941544831468c41852082902),(208,p 0xcb2c98941344831468c41852082902),(417,p 0xcb2c94941344831468a41852082902),(1041,p 0x195494a489a318a),(209,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step10391 : Forces 13 101 8 [1,2,0,7,6,0,0,4,0,0,0,5] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step22116 : Forces 13 101 9 [1,2,0,0,6,7,0,4,0,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step22117 : Forces 13 101 9 [1,2,8,0,6,7,0,4,0,0,0,5] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step22118 : Forces 13 101 9 [1,2,0,8,6,7,0,4,0,0,0,5] [] Required := by
  refine priced 9997 [(476,p 0x65964c4a0a94730839441c834618830c2),(119,p 0x32cb25a504c939839ca24418820c2),(357,p 0x32cae52504c939839ca24418820c2),(238,p 0x1965525282241cc24418820c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step22119 : Forces 13 101 9 [1,2,0,0,6,7,8,4,0,0,0,5] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step22120 : Forces 13 101 9 [1,2,0,0,6,7,0,4,8,0,0,5] [] Required := by
  refine priced 10003 [(256,p 0x659314918a41728e612728f2c518828c2),(513,p 0x659314918a41324e610728f2c518828c2),(257,p 0x659314918a41324e610728d2c518828c2)] ?_
  decide +kernel

theorem step22121 : Forces 13 101 9 [1,2,0,0,6,7,0,4,0,8,0,5] [] Required := by
  refine priced 10003 [(741,p 0x64c5a8c98941528e612728f34618830c2),(370,p 0xc96b5094a488e73091c318818c2)] ?_
  decide +kernel

theorem step22122 : Forces 13 101 9 [1,2,0,0,6,7,0,4,0,0,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step10392 : Forces 13 101 8 [1,2,0,0,6,7,0,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step22116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22117⟩, step22118⟩, True.intro⟩, True.intro⟩, step22119⟩, True.intro⟩, step22120⟩, step22121⟩, step22122⟩, True.intro⟩
  decide +kernel

theorem step22123 : Forces 13 101 9 [1,2,0,0,6,0,7,4,0,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step22124 : Forces 13 101 9 [1,2,8,0,6,0,7,4,0,0,0,5] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step22125 : Forces 13 101 9 [1,2,0,8,6,0,7,4,0,0,0,5] [] Required := by
  refine priced 9997 [(357,p 0x65964c4a0524e4c8314418834518828c2),(357,p 0x65964c4a04a4e4c831439882c518828c2),(357,p 0x65964a4a04a4e44831439882c518828c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step22126 : Forces 13 101 9 [1,2,0,0,6,8,7,4,0,0,0,5] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step22127 : Forces 13 101 9 [1,2,0,0,6,0,7,4,8,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x659314916a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step22128 : Forces 13 101 9 [1,2,0,0,6,0,7,4,0,8,0,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c990628f2c518828c2),(666,p 0x64c5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step49925 : Forces 13 101 10 [1,2,0,0,6,0,7,4,0,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49926 : Forces 13 101 10 [1,2,9,0,6,0,7,4,0,0,8,5] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step49927 : Forces 13 101 10 [1,2,0,9,6,0,7,4,0,0,8,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49928 : Forces 13 101 10 [1,2,0,0,6,9,7,4,0,0,8,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49929 : Forces 13 101 10 [1,2,0,0,6,0,7,4,9,0,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step100568 : Forces 13 101 11 [1,2,0,0,6,0,7,4,0,9,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100569 : Forces 13 101 11 [1,2,10,0,6,0,7,4,0,9,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100570 : Forces 13 101 11 [1,2,0,10,6,0,7,4,0,9,8,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step100571 : Forces 13 101 11 [1,2,0,0,6,10,7,4,0,9,8,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step100572 : Forces 13 101 11 [1,2,0,0,6,0,7,4,10,9,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49930 : Forces 13 101 10 [1,2,0,0,6,0,7,4,0,9,8,5] [] Required := by
  refine splitGap ?_ step100568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100569⟩, step100570⟩, True.intro⟩, step100571⟩, True.intro⟩, True.intro⟩, step100572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22129 : Forces 13 101 9 [1,2,0,0,6,0,7,4,0,0,8,5] [] Required := by
  refine splitGap ?_ step49925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49926⟩, step49927⟩, True.intro⟩, step49928⟩, True.intro⟩, True.intro⟩, step49929⟩, step49930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10393 : Forces 13 101 8 [1,2,0,0,6,0,7,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step22123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22124⟩, step22125⟩, True.intro⟩, step22126⟩, True.intro⟩, True.intro⟩, step22127⟩, step22128⟩, step22129⟩, True.intro⟩
  decide +kernel

theorem step10394 : Forces 13 101 8 [1,2,0,0,6,0,0,4,7,0,0,5] [] Required := by
  refine priced 10003 [(526,p 0xcb2629231482a992628f2c518828c2),(527,p 0xcb26292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step22130 : Forces 13 101 9 [1,2,0,0,6,0,0,4,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22131 : Forces 13 101 9 [1,2,8,0,6,0,0,4,0,7,0,5] [] Required := by
  refine priced 9999 [(690,p 0x64c5a8c9694154c831468a41852082902),(344,p 0x64c5a8b94941344831468a41852082902),(345,p 0x192d6a1294913463142108),(345,p 0x192d6a12948f3463142108),(345,p 0x18b5894a479a318a)] ?_
  decide +kernel

theorem step22132 : Forces 13 101 9 [1,2,0,8,6,0,0,4,0,7,0,5] [] Required := by
  refine priced 9999 [(278,p 0x64c5a8c9894134c831441882c518828c2),(555,p 0x64c5a8c9894134c831439882c518828c2),(278,p 0x64c5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step49931 : Forces 13 101 10 [1,2,0,0,6,8,0,4,0,7,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49932 : Forces 13 101 10 [1,2,9,0,6,8,0,4,0,7,0,5] [] Required := by
  refine priced 9999 [(161,p 0x3262d464c4a0a94730939478c41862083102),(484,p 0x3262d464c4a0a92730839478c41862083102),(968,p 0x64b5a8992940839c2108),(645,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step49933 : Forces 13 101 10 [1,2,0,9,6,8,0,4,0,7,0,5] [] Required := by
  refine priced 10005 [(114,p 0x3262d464c4a0a94730939441c844818840c2),(38,p 0x3262d464c4a0992730839441c834618830c2),(795,p 0x3262d464c4a0992730839439c82c518828c2),(38,p 0x3262d454a4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step49934 : Forces 13 101 10 [1,2,0,0,6,8,9,4,0,7,0,5] [] Required := by
  refine priced 10006 [(233,p 0x3262d464c4a0624e31261492913c618830c2),(232,p 0x19316a2a5250252712930d24418820c2),(698,p 0xc98b515292812938d24418820c2),(465,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step49935 : Forces 13 101 10 [1,2,0,0,6,8,0,4,9,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step49936 : Forces 13 101 10 [1,2,0,0,6,8,0,4,0,7,9,5] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step22133 : Forces 13 101 9 [1,2,0,0,6,8,0,4,0,7,0,5] [] Required := by
  refine splitGap ?_ step49931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49932⟩, step49933⟩, True.intro⟩, True.intro⟩, step49934⟩, True.intro⟩, step49935⟩, True.intro⟩, step49936⟩, True.intro⟩
  decide +kernel

theorem step49937 : Forces 13 101 10 [1,2,0,0,6,0,8,4,0,7,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49938 : Forces 13 101 10 [1,2,9,0,6,0,8,4,0,7,0,5] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step49939 : Forces 13 101 10 [1,2,0,9,6,0,8,4,0,7,0,5] [] Required := by
  refine priced 10003 [(41,p 0x3262d464c4a05a4e549314418844818840c2),(906,p 0x3262d464c4a04a4e4c831439882c518828c2),(123,p 0x19316a2a4a5044831439882c518828c2)] ?_
  decide +kernel

theorem step49940 : Forces 13 101 10 [1,2,0,0,6,9,8,4,0,7,0,5] [] Required := by
  refine priced 10006 [(233,p 0x3262d464c4a0624e31261492913c618830c2),(232,p 0x19316a2a5250252712930d24418820c2),(698,p 0xc98b515292812938d24418820c2),(465,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step49941 : Forces 13 101 10 [1,2,0,0,6,0,8,4,9,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step100573 : Forces 13 101 11 [1,2,0,0,6,0,8,4,0,7,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100574 : Forces 13 101 11 [1,2,10,0,6,0,8,4,0,7,9,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step100575 : Forces 13 101 11 [1,2,0,10,6,0,8,4,0,7,9,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step100576 : Forces 13 101 11 [1,2,0,0,6,10,8,4,0,7,9,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step100577 : Forces 13 101 11 [1,2,0,0,6,0,8,4,10,7,9,5] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step49942 : Forces 13 101 10 [1,2,0,0,6,0,8,4,0,7,9,5] [] Required := by
  refine splitGap ?_ step100573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100574⟩, step100575⟩, True.intro⟩, step100576⟩, True.intro⟩, True.intro⟩, step100577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22134 : Forces 13 101 9 [1,2,0,0,6,0,8,4,0,7,0,5] [] Required := by
  refine splitGap ?_ step49937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49938⟩, step49939⟩, True.intro⟩, step49940⟩, True.intro⟩, True.intro⟩, step49941⟩, True.intro⟩, step49942⟩, True.intro⟩
  decide +kernel

theorem step22135 : Forces 13 101 9 [1,2,0,0,6,0,0,4,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step49943 : Forces 13 101 10 [1,2,0,0,6,0,0,4,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49944 : Forces 13 101 10 [1,2,9,0,6,0,0,4,0,7,8,5] [] Required := by
  refine priced 9999 [(769,p 0xc96941344831468a41852082902),(769,p 0x99294113463142908),(770,p 0x99294113463142108),(769,p 0x1294913463142108)] ?_
  decide +kernel

theorem step49945 : Forces 13 101 10 [1,2,0,9,6,0,0,4,0,7,8,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49946 : Forces 13 101 10 [1,2,0,0,6,9,0,4,0,7,8,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step49947 : Forces 13 101 10 [1,2,0,0,6,0,9,4,0,7,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49948 : Forces 13 101 10 [1,2,0,0,6,0,0,4,9,7,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22136 : Forces 13 101 9 [1,2,0,0,6,0,0,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step49943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49944⟩, step49945⟩, True.intro⟩, step49946⟩, step49947⟩, True.intro⟩, step49948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10395 : Forces 13 101 8 [1,2,0,0,6,0,0,4,0,7,0,5] [] Required := by
  refine splitGap ?_ step22130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22131⟩, step22132⟩, True.intro⟩, step22133⟩, step22134⟩, True.intro⟩, step22135⟩, True.intro⟩, step22136⟩, True.intro⟩
  decide +kernel

theorem step22137 : Forces 13 101 9 [1,2,0,0,6,0,0,4,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22138 : Forces 13 101 9 [1,2,8,0,6,0,0,4,0,0,7,5] [] Required := by
  refine priced 10000 [(455,p 0x32c96941344831468a41852082902),(454,p 0x32b94941344831468a41852082902),(1818,p 0x2e99294113463142108)] ?_
  decide +kernel

theorem step22139 : Forces 13 101 9 [1,2,0,8,6,0,0,4,0,0,7,5] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step49949 : Forces 13 101 10 [1,2,0,0,6,8,0,4,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49950 : Forces 13 101 10 [1,2,9,0,6,8,0,4,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49951 : Forces 13 101 10 [1,2,0,9,6,8,0,4,0,0,7,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49952 : Forces 13 101 10 [1,2,0,0,6,8,9,4,0,0,7,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49953 : Forces 13 101 10 [1,2,0,0,6,8,0,4,9,0,7,5] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41524e612728d34618830c2),(555,p 0x19314916a41324e610728d24418820c2)] ?_
  decide +kernel

theorem step100578 : Forces 13 101 11 [1,2,0,0,6,8,0,4,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100579 : Forces 13 101 11 [1,2,10,0,6,8,0,4,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100580 : Forces 13 101 11 [1,2,0,10,6,8,0,4,0,9,7,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step100581 : Forces 13 101 11 [1,2,0,0,6,8,10,4,0,9,7,5] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step100582 : Forces 13 101 11 [1,2,0,0,6,8,0,4,10,9,7,5] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step49954 : Forces 13 101 10 [1,2,0,0,6,8,0,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step100578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100579⟩, step100580⟩, True.intro⟩, True.intro⟩, step100581⟩, True.intro⟩, step100582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22140 : Forces 13 101 9 [1,2,0,0,6,8,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step49949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49950⟩, step49951⟩, True.intro⟩, True.intro⟩, step49952⟩, True.intro⟩, step49953⟩, step49954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22141 : Forces 13 101 9 [1,2,0,0,6,0,8,4,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step22142 : Forces 13 101 9 [1,2,0,0,6,0,0,4,8,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step49955 : Forces 13 101 10 [1,2,0,0,6,0,0,4,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49956 : Forces 13 101 10 [1,2,9,0,6,0,0,4,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49957 : Forces 13 101 10 [1,2,0,9,6,0,0,4,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49958 : Forces 13 101 10 [1,2,0,0,6,9,0,4,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step100583 : Forces 13 101 11 [1,2,0,0,6,0,9,4,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100584 : Forces 13 101 11 [1,2,10,0,6,0,9,4,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100585 : Forces 13 101 11 [1,2,0,10,6,0,9,4,0,8,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step165827 : Forces 13 101 12 [1,2,0,0,6,10,9,4,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step165828 : Forces 13 101 12 [1,2,11,0,6,10,9,4,0,8,7,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step165829 : Forces 13 101 12 [1,2,0,11,6,10,9,4,0,8,7,5] [] Required := by
  refine priced 9996 [(345,p 0xc98940a49c4a4c34518828c2),(345,p 0x64b4a0524e34518828c2),(344,p 0x64b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step165830 : Forces 13 101 12 [1,2,0,0,6,10,9,4,11,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100586 : Forces 13 101 11 [1,2,0,0,6,10,9,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step165827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165828⟩, step165829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100587 : Forces 13 101 11 [1,2,0,0,6,0,9,4,10,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49959 : Forces 13 101 10 [1,2,0,0,6,0,9,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step100583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100584⟩, step100585⟩, True.intro⟩, step100586⟩, True.intro⟩, True.intro⟩, step100587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49960 : Forces 13 101 10 [1,2,0,0,6,0,0,4,9,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22143 : Forces 13 101 9 [1,2,0,0,6,0,0,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step49955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49956⟩, step49957⟩, True.intro⟩, step49958⟩, step49959⟩, True.intro⟩, step49960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10396 : Forces 13 101 8 [1,2,0,0,6,0,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step22137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22138⟩, step22139⟩, True.intro⟩, step22140⟩, step22141⟩, True.intro⟩, step22142⟩, step22143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4161 : Forces 13 101 7 [1,2,0,0,6,0,0,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step10389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10390⟩, step10391⟩, True.intro⟩, step10392⟩, step10393⟩, True.intro⟩, step10394⟩, step10395⟩, step10396⟩, True.intro⟩
  decide +kernel

end Pure13L101
