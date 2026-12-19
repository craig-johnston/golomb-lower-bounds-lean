import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3418 : Forces 13 101 6 [0,1,0,0,0,0,2,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x1965925072689e58a310b),(1,p 0x1965325072279a4883109),(1,p 0x194d321071e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step45719 : Forces 13 101 9 [5,1,0,0,0,0,2,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45720 : Forces 13 101 9 [5,1,8,0,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 9999 [(1333,p 0x6594c941c89e58a41852082102),(667,p 0x65344841c7962108),(1000,p 0x4d121071e294a)] ?_
  decide +kernel

theorem step93789 : Forces 13 101 10 [5,1,0,8,0,0,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93790 : Forces 13 101 10 [5,1,9,8,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step93791 : Forces 13 101 10 [5,1,0,8,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x32caa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step93792 : Forces 13 101 10 [5,1,0,8,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x32ca64a0e210622394824418820c2),(834,p 0x32ca64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step93793 : Forces 13 101 10 [5,1,0,8,0,0,2,9,0,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x32c98940b49c9a241482c518828c2),(1,p 0x32c94940949c8a239482c518820c2),(2,p 0x32a92940949c89e294824418820c2),(1,p 0xc92948f14a50e18c4)] ?_
  decide +kernel

theorem step93794 : Forces 13 101 10 [5,1,0,8,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 10004 [(242,p 0x32629264c41c9a239482c518828c2),(434,p 0x32629254941c9a239482c518820c2),(145,p 0x3262924c941c89e31482c518820c2),(387,p 0x3262924c941c89e314824418820c2),(145,p 0x3262924c941c89e294824418820c2)] ?_
  decide +kernel

theorem step93795 : Forces 13 101 10 [5,1,0,8,0,0,2,0,0,9,4,3] [] Required := by
  refine priced 10000 [(231,p 0x1964c41c9a241482c518828c2),(47,p 0x1954941c89e31482c518828c2),(926,p 0x194c941c89e314824418820c2),(46,p 0x194c941c79e294824418820c2),(833,p 0x9a2420e3cb14a40e18c4)] ?_
  decide +kernel

theorem step45721 : Forces 13 101 9 [5,1,0,8,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step93789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93790⟩, True.intro⟩, step93791⟩, step93792⟩, True.intro⟩, step93793⟩, step93794⟩, step93795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93796 : Forces 13 101 10 [5,1,0,0,8,0,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93797 : Forces 13 101 10 [5,1,9,0,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32ca64a0e44831458a41852082102),(1,p 0x1965325071e398a2c420c2104),(2,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step93798 : Forces 13 101 10 [5,1,0,9,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x32caa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step93799 : Forces 13 101 10 [5,1,0,0,8,9,2,0,0,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e250610828f2c518820c2),(1,p 0x32ca64a0e210610828f24418820c2),(1,p 0x19653250710830d24418818c2),(2,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step93800 : Forces 13 101 10 [5,1,0,0,8,0,2,9,0,0,4,3] [] Required := by
  refine priced 25 [(2,p 0x32c96940a49c990628f2c518828c2),(1,p 0x32a92940949c88e628b24418818c2),(1,p 0xc92948731848e18c4)] ?_
  decide +kernel

theorem step93801 : Forces 13 101 10 [5,1,0,0,8,0,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x32629254a41c990628f2c518828c2),(715,p 0x3262924c941c88e628b24418818c2)] ?_
  decide +kernel

theorem step93802 : Forces 13 101 10 [5,1,0,0,8,0,2,0,0,9,4,3] [] Required := by
  refine priced 9999 [(294,p 0x1964b41c990628f2c518828c2),(588,p 0x1954a41c890628f2c518820c2),(883,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45722 : Forces 13 101 9 [5,1,0,0,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step93796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93797⟩, step93798⟩, True.intro⟩, step93799⟩, True.intro⟩, step93800⟩, step93801⟩, step93802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45723 : Forces 13 101 9 [5,1,0,0,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(230,p 0x65964c41c620c4d13c718838c2),(919,p 0x6594c941c420c3cd24418820c2),(115,p 0x6534c941c420c3cb1c318818c2),(115,p 0x65344841c420c3cb1c318818c2),(115,p 0x65344841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step45724 : Forces 13 101 9 [5,1,0,0,0,0,2,8,0,0,4,3] [] Required := by
  refine priced 10001 [(631,p 0x65931281693934512c518828c2),(486,p 0x65525281293913cb24418820c2),(97,p 0xc9294913cb1c318818c2),(48,p 0xc92948f2cb1c318818c2),(291,p 0xb92948f2c91c318818c2),(49,p 0x5c94a479648e18c4)] ?_
  decide +kernel

theorem step45725 : Forces 13 101 9 [5,1,0,0,0,0,2,0,8,0,4,3] [] Required := by
  refine priced 10004 [(179,p 0x64c524c96839344f2c518828c2),(535,p 0x64c524a92839344f2c518828c2),(715,p 0x64c52499283913cb24418818c2)] ?_
  decide +kernel

theorem step45726 : Forces 13 101 9 [5,1,0,0,0,0,2,0,0,8,4,3] [] Required := by
  refine priced 10002 [(123,p 0x32c98839344f2c518828c2),(124,p 0x32c98839144f2c518820c2),(988,p 0x3299283913cd24418820c2),(987,p 0x1344841c79648e18c4),(741,p 0x162108)] ?_
  decide +kernel

theorem step20137 : Forces 13 101 8 [5,1,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step45719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45720⟩, step45721⟩, step45722⟩, step45723⟩, True.intro⟩, step45724⟩, step45725⟩, step45726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9075 : Forces 13 101 7 [5,1,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20137
  decide +kernel

theorem step3419 : Forces 13 101 6 [5,1,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step9075
  decide +kernel

theorem step3420 : Forces 13 101 6 [0,1,5,0,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f14830a410b),(1,p 0xcb299283913cd1083084109),(1,p 0x194d321071e68a4207),(6,p 0x3)] ?_
  decide +kernel

theorem step3421 : Forces 13 101 6 [0,1,0,5,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(471,p 0xcb2c96839344829068a310b),(117,p 0xcb2b9283913c729058a3109),(118,p 0xcb299283913c72905883109),(118,p 0xcb299283913c62904883109),(117,p 0xcb299083913c62904883109),(353,p 0xcae99083913462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3422 : Forces 13 101 6 [0,1,0,0,5,0,2,0,0,0,4,3] [] Required := by
  refine priced 40 [(1,p 0xcb2c98839324c51e58a310b),(2,p 0xcb2a92839120c51e58a310b),(1,p 0xcb2992839120c51658a3107),(1,p 0xcaa992838f1cc5163863107),(1,p 0xcaa890838f1cc5163863107),(1,p 0x5),(14,p 0x3)] ?_
  decide +kernel

theorem step3423 : Forces 13 101 6 [0,1,0,0,0,5,2,0,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step3424 : Forces 13 101 6 [0,1,0,0,0,0,2,5,0,0,4,3] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

theorem step3425 : Forces 13 101 6 [0,1,0,0,0,0,2,0,5,0,4,3] [] Required := by
  refine priced 10001 [(435,p 0xc98a49929072699e68c310b),(217,p 0xc98a49525072679a58a3109),(218,p 0xc98a49525072679a4883109),(434,p 0xc98a49325071e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step3426 : Forces 13 101 6 [0,1,0,0,0,0,2,0,0,5,4,3] [] Required := by
  refine priced 10000 [(588,p 0x65929072289e58a3109),(588,p 0x5d521072279a4883109),(589,p 0x55121071e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step1039 : Forces 13 101 5 [0,1,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step3418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3419⟩, True.intro⟩, step3420⟩, step3421⟩, step3422⟩, step3423⟩, True.intro⟩, step3424⟩, step3425⟩, step3426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225 : Forces 13 101 4 [0,1,0,0,0,0,0,2,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x1965964c4a09a689e58a310b),(1,p 0x196596494a09a279a4883109),(1,p 0x196594c94a089e6963863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step226 : Forces 13 101 4 [3,1,0,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb262505d545134618830c2),(222,p 0xcb2cb2625055344f2c518828c2),(445,p 0xcb2cb25a504d144d2c518820c2),(222,p 0xcb2caa4a5045134b24418818c2),(222,p 0xcb2ca64a504513491c318818c2),(1334,p 0x325ad6),(3333,p 0x6318)] ?_
  decide +kernel

theorem step227 : Forces 13 101 4 [0,1,3,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0xcb2cb262504d344f14830a410b),(1,p 0xcb2cb24a504d13cd1083084109),(1,p 0x196594c94a089e68a4207),(6,p 0x18c603)] ?_
  decide +kernel

theorem step228 : Forces 13 101 4 [0,1,0,3,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10001 [(268,p 0xcb2cb2625065544829068a310b),(17,p 0xcb2cb262504d344729068a310b),(453,p 0xcb2cb262504d344729058a310b),(17,p 0xcb2cb262504513c629058a310b),(470,p 0xcb2caa4a504513462904883109),(25,p 0xcb2629444d2c52904883105),(59,p 0x659314a0c6305),(4178,p 0x18c603)] ?_
  decide +kernel

theorem step229 : Forces 13 101 4 [0,1,0,0,3,0,0,2,0,0,0,0] [] Required := by
  refine priced 10000 [(833,p 0xcb2cb262504d320c51e58a310b),(834,p 0xcb2ca64a5044f18c5163863107),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step230 : Forces 13 101 4 [0,1,0,0,0,3,0,2,0,0,0,0] [] Required := by
  refine priced 10002 [(335,p 0xcb2cb262504c93988a268c310d),(104,p 0xcb2cb262504c939889a6883109),(335,p 0xcb2cb262504c939889a4883109),(105,p 0xcb2cb2625044839889a4883109),(167,p 0xcb2caa4a5044839869a4883109),(126,p 0xcb2ca64a5044839869a4863107),(334,p 0xcb2ca64a504483986923863107),(42,p 0x32c94a505),(188,p 0xc98b585),(42,p 0x18c605),(3222,p 0x18c603)] ?_
  decide +kernel

theorem step231 : Forces 13 101 4 [0,1,0,0,0,0,3,2,0,0,0,0] [] Required := by
  refine priced 10002 [(256,p 0xcb2cb26250312732aa28903111),(79,p 0xcb2cb2625031272689e58a310b),(275,p 0xcb2cb2625031272289a58a310b),(79,p 0xcb2cb2625025272289a58a310b),(39,p 0x65965325281e6964883107),(237,p 0x1965925291e5924883107),(39,p 0x1965925291e5923863107),(4744,p 0x18c603)] ?_
  decide +kernel

theorem step232 : Forces 13 101 4 [0,1,0,0,0,0,0,2,3,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0xcb2c98a48c520aa699e68c310b),(217,p 0xcb2c98a48a5209a679a58a3109),(218,p 0xcb2c98a48a5209a679a4883109),(434,p 0x65964c52499e7964883107),(1305,p 0xc96b585),(2174,p 0x18c603)] ?_
  decide +kernel

theorem step233 : Forces 13 101 4 [0,1,0,0,0,0,0,2,0,3,0,0] [] Required := by
  refine priced 10000 [(588,p 0xcb262d464c4a0aa289e58a3109),(588,p 0xcb262d45ca4a08a279a4883109),(589,p 0x32c98b50a4a489e6963863107),(3529,p 0x18c603)] ?_
  decide +kernel

theorem step234 : Forces 13 101 4 [0,1,0,0,0,0,0,2,0,0,3,0] [] Required := by
  refine priced 10001 [(161,p 0xc98c59964c4a0aa689e58a310b),(565,p 0xc98c59964c4a09a689e58a310b),(161,p 0xc98c59964c4a09a289a58a3109),(242,p 0xc98c5994c94a08a26964883107),(81,p 0xc98c5994c94a08a26963863107),(161,p 0xc98c5994c94a08a26923863107),(81,p 0xc98c5994c94a089e6923863107),(80,p 0x64c62c5a9418c6084205),(81,p 0x318c0c6305),(3629,p 0x18c603)] ?_
  decide +kernel

theorem step1040 : Forces 13 101 5 [0,1,0,0,0,0,0,2,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x65964c4a09a689e58a310b),(1,p 0x6596494a09a279a4883109),(1,p 0x6594c94a089e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9076 : Forces 13 101 7 [4,1,0,0,0,0,0,2,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step9077 : Forces 13 101 7 [4,1,6,0,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(385,p 0x1965931282a9a268c41862083102),(384,p 0x196592d282a9a268a41852082902),(385,p 0x6572529226962108),(1154,p 0x6552529226962108),(384,p 0x195494a46962108)] ?_
  decide +kernel

theorem step9078 : Forces 13 101 7 [4,1,0,6,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(333,p 0x1965931282a9a241482c518828c2),(334,p 0x196593128269a239482c518828c2),(333,p 0x1965729282689e314824418820c2),(333,p 0x1965525282289a314824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step9079 : Forces 13 101 7 [4,1,0,0,6,0,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(385,p 0x1965931282e992629134618828c2),(384,p 0x19659312826890628d2c518828c2),(769,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20138 : Forces 13 101 8 [4,1,0,0,0,6,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20139 : Forces 13 101 8 [4,1,7,0,0,6,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(588,p 0xcb2c98941524e62268c41862083102),(588,p 0xcb2a92941120e61a48841842082102),(589,p 0xcae99294111ce61a2108),(588,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step20140 : Forces 13 101 8 [4,1,0,7,0,6,0,2,0,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0xcb2c98941728e622414834618830c2),(555,p 0xcb2b94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step20141 : Forces 13 101 8 [4,1,0,0,7,6,0,2,0,0,0,3] [] Required := by
  refine priced 10003 [(333,p 0xcb2c98941528e612729134618830c2),(334,p 0xcb2c98941528e612728d34618830c2),(666,p 0x6594c94a088e730b1c318818c2),(667,p 0x2e5294)] ?_
  decide +kernel

theorem step20142 : Forces 13 101 8 [4,1,0,0,0,6,7,2,0,0,0,3] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20143 : Forces 13 101 8 [4,1,0,0,0,6,0,2,7,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0xcb2629231482e51cc4cf34618830c2),(166,p 0xcb2629231482a49cc44d34618830c2),(334,p 0xcb262922d482649cc3cd24418820c2),(83,p 0xcb25a9229482649cc3cb24418820c2),(167,p 0x64a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step20144 : Forces 13 101 8 [4,1,0,0,0,6,0,2,0,7,0,3] [] Required := by
  refine priced 10001 [(248,p 0xc98b51931282e51cc45134618830c2),(355,p 0xc98b51931282a49cc44f34618828c2),(106,p 0xc98b51931282a49cc44d2c518820c2),(284,p 0xc98b51529282241cc34b24418818c2),(284,p 0xc98b51325282241cc3491c318818c2)] ?_
  decide +kernel

theorem step45727 : Forces 13 101 9 [4,1,0,0,0,6,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45728 : Forces 13 101 9 [4,1,8,0,0,6,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(411,p 0x32c98941524e62268c41852082902),(222,p 0x32c98941324e62268c41852082902),(126,p 0x32c96941320e62268a41852082902),(159,p 0x32b94941320e62258a41852082902),(601,p 0xca64a504483986922106),(32,p 0x32992940839c5922106),(31,p 0xa92948839c294a)] ?_
  decide +kernel

theorem step45729 : Forces 13 101 9 [4,1,0,8,0,6,0,2,0,0,7,3] [] Required := by
  refine priced 9997 [(288,p 0x32c98941728e622414834618830c2),(72,p 0x32c98941728e622414834618828c2),(287,p 0x32c98941524e622414834618828c2),(432,p 0x32a94941320e61a294824418820c2)] ?_
  decide +kernel

theorem step45730 : Forces 13 101 9 [4,1,0,0,8,6,0,2,0,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0x32c98941524e610728f34618828c2),(277,p 0x32c98941324e610728d2c518820c2),(556,p 0x194c94a0890730b1c318818c2)] ?_
  decide +kernel

theorem step45731 : Forces 13 101 9 [4,1,0,0,0,6,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step45732 : Forces 13 101 9 [4,1,0,0,0,6,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step93803 : Forces 13 101 10 [4,1,0,0,0,6,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93804 : Forces 13 101 10 [4,1,9,0,0,6,0,2,0,8,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93805 : Forces 13 101 10 [4,1,0,9,0,6,0,2,0,8,7,3] [] Required := by
  refine priced 17 [(1,p 0xc98941728e622414834618830c2),(1,p 0xa94941120e61a294824418818c2)] ?_
  decide +kernel

theorem step93806 : Forces 13 101 10 [4,1,0,0,9,6,0,2,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93807 : Forces 13 101 10 [4,1,0,0,0,6,9,2,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93808 : Forces 13 101 10 [4,1,0,0,0,6,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45733 : Forces 13 101 9 [4,1,0,0,0,6,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step93803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93804⟩, step93805⟩, step93806⟩, True.intro⟩, step93807⟩, True.intro⟩, step93808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20145 : Forces 13 101 8 [4,1,0,0,0,6,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step45727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45728⟩, step45729⟩, step45730⟩, True.intro⟩, step45731⟩, True.intro⟩, step45732⟩, step45733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9080 : Forces 13 101 7 [4,1,0,0,0,6,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step20138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20139⟩, step20140⟩, step20141⟩, True.intro⟩, step20142⟩, True.intro⟩, step20143⟩, step20144⟩, step20145⟩, True.intro⟩
  decide +kernel

theorem step9081 : Forces 13 101 7 [4,1,0,0,0,0,6,2,0,0,0,3] [] Required := by
  refine priced 9999 [(333,p 0x1965931281693934512c518828c2),(500,p 0x196592d2814939344f2c518828c2),(167,p 0x1965525281293913cb24418820c2),(167,p 0xcb299294113491c318818c2),(333,p 0xc96a50f2c91c318818c2)] ?_
  decide +kernel

theorem step9082 : Forces 13 101 7 [4,1,0,0,0,0,0,2,6,0,0,3] [] Required := by
  refine priced 10001 [(119,p 0x1964c52462906554d334618830c2),(60,p 0x1964c52462905534cf34618830c2),(758,p 0x1964c524629055344d2c518828c2),(90,p 0xcae52924d134b24418820c2),(163,p 0x62d63cd2c91c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20146 : Forces 13 101 8 [4,1,0,0,0,0,0,2,0,6,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20147 : Forces 13 101 8 [4,1,7,0,0,0,0,2,0,6,0,3] [] Required := by
  refine priced 10002 [(667,p 0xc98b51931282a9a268c41862082902),(444,p 0xc98b51729282289a58841842082102),(445,p 0x325ad42529226962108),(444,p 0xb5ac89a294a),(444,p 0xb5ac79a294a),(223,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20148 : Forces 13 101 8 [4,1,0,7,0,0,0,2,0,6,0,3] [] Required := by
  refine priced 10002 [(273,p 0xc98b51931282eaa2414834618830c2),(55,p 0xc98b51931282a9a2414834618830c2),(273,p 0xc98b51931282a9a241482c518828c2),(109,p 0xc98b51931282a8a239482c518828c2),(438,p 0xc98b51529282289a294824418820c2),(109,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step20149 : Forces 13 101 8 [4,1,0,0,7,0,0,2,0,6,0,3] [] Required := by
  refine priced 10000 [(385,p 0xc98b51931282a990629134618828c2),(384,p 0xc98b51931282a890628d2c518828c2),(385,p 0xc98b51525282288c628b1c318818c2),(384,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20150 : Forces 13 101 8 [4,1,0,0,0,7,0,2,0,6,0,3] [] Required := by
  refine priced 10002 [(109,p 0xc98b51931282e51cc45134618828c2),(326,p 0xc98b51931282a49cc45134618828c2),(217,p 0xc98b51931282641cc44d2c518820c2),(435,p 0xc98b51529282241cc34b24418818c2),(435,p 0xc98b51525282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step20151 : Forces 13 101 8 [4,1,0,0,0,0,7,2,0,6,0,3] [] Required := by
  refine priced 10000 [(741,p 0xc98b5192d2814939344f2c518828c2),(370,p 0xc98b51529281293913cb24418820c2),(370,p 0x64c5a8992941134b1c318818c2)] ?_
  decide +kernel

theorem step20152 : Forces 13 101 8 [4,1,0,0,0,0,0,2,7,6,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step45734 : Forces 13 101 9 [4,1,0,0,0,0,0,2,0,6,7,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45735 : Forces 13 101 9 [4,1,8,0,0,0,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step45736 : Forces 13 101 9 [4,1,0,8,0,0,0,2,0,6,7,3] [] Required := by
  refine priced 42 [(1,p 0x1931282e9a2414834618830c2),(2,p 0x1931282a9a241482c518828c2),(2,p 0x1529282289a294824418820c2)] ?_
  decide +kernel

theorem step45737 : Forces 13 101 9 [4,1,0,0,8,0,0,2,0,6,7,3] [] Required := by
  refine priced 10000 [(294,p 0x1931282a990629134618828c2),(294,p 0x1931282a890628d2c518828c2),(294,p 0x19312826890628d2c518820c2),(589,p 0x1325282288c628b1c318818c2)] ?_
  decide +kernel

theorem step93809 : Forces 13 101 10 [4,1,0,0,0,8,0,2,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93810 : Forces 13 101 10 [4,1,9,0,0,8,0,2,0,6,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step240215 : Forces 13 101 12 [4,1,0,9,0,8,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240216 : Forces 13 101 12 [4,1,11,9,0,8,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step240217 : Forces 13 101 12 [4,1,0,9,11,8,0,2,0,6,7,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step240218 : Forces 13 101 12 [4,1,0,9,0,8,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step240219 : Forces 13 101 12 [4,1,0,9,0,8,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step157525 : Forces 13 101 11 [4,1,0,9,0,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step240215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240216⟩, True.intro⟩, step240217⟩, True.intro⟩, step240218⟩, True.intro⟩, step240219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93811 : Forces 13 101 10 [4,1,0,9,0,8,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step157525
  decide +kernel

theorem step240220 : Forces 13 101 12 [4,1,0,0,9,8,0,2,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240221 : Forces 13 101 12 [4,1,11,0,9,8,0,2,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step240222 : Forces 13 101 12 [4,1,0,11,9,8,0,2,0,6,7,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step240223 : Forces 13 101 12 [4,1,0,0,9,8,11,2,0,6,7,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step240224 : Forces 13 101 12 [4,1,0,0,9,8,0,2,11,6,7,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step157526 : Forces 13 101 11 [4,1,0,0,9,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step240220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240221⟩, step240222⟩, True.intro⟩, True.intro⟩, step240223⟩, True.intro⟩, step240224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93812 : Forces 13 101 10 [4,1,0,0,9,8,0,2,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step157526
  decide +kernel

theorem step93813 : Forces 13 101 10 [4,1,0,0,0,8,9,2,0,6,7,3] [] Required := by
  refine priced 9999 [(769,p 0x64b4a04a4e3cd24418820c2),(769,p 0x2a4a5034b1c318818c2),(1539,p 0x25291648e18c4),(2308,p 0x162108)] ?_
  decide +kernel

theorem step93814 : Forces 13 101 10 [4,1,0,0,0,8,0,2,9,6,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45738 : Forces 13 101 9 [4,1,0,0,0,8,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step93809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93810⟩, step93811⟩, step93812⟩, True.intro⟩, step93813⟩, True.intro⟩, step93814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45739 : Forces 13 101 9 [4,1,0,0,0,0,8,2,0,6,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step45740 : Forces 13 101 9 [4,1,0,0,0,0,0,2,8,6,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step20153 : Forces 13 101 8 [4,1,0,0,0,0,0,2,0,6,7,3] [] Required := by
  refine splitGap ?_ step45734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45735⟩, step45736⟩, step45737⟩, step45738⟩, step45739⟩, True.intro⟩, step45740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9083 : Forces 13 101 7 [4,1,0,0,0,0,0,2,0,6,0,3] [] Required := by
  refine splitGap ?_ step20146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20147⟩, step20148⟩, step20149⟩, step20150⟩, step20151⟩, True.intro⟩, step20152⟩, True.intro⟩, step20153⟩, True.intro⟩
  decide +kernel

end Pure13L101
