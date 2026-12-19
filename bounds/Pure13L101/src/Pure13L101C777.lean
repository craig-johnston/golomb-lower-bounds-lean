import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14315 : Forces 13 101 8 [1,3,5,0,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a278a41852082902),(1,p 0x1965925282689e68841842082102),(1,p 0x1965325282279a2908)] ?_
  decide +kernel

theorem step14316 : Forces 13 101 8 [1,3,5,7,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0xcb2c9894154d118a40c51852882942),(222,p 0xcb2c9894134d118a40c51852882942),(126,p 0xcb2c96941345118a40a51852882942),(159,p 0xcb2b94941345114a40a51852882942),(601,p 0x6594c94a08a2314a),(32,p 0x6594c94a089a294a),(31,p 0x195494a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step14317 : Forces 13 101 8 [1,3,5,0,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 10002 [(208,p 0xcb2c9894154c831468c41862083102),(417,p 0xcb2c94941544831468a41852082902),(417,p 0xcb2b94941344831468a41852082902),(1875,p 0x65525291e318c),(208,p 0x5294)] ?_
  decide +kernel

theorem step122718 : Forces 13 101 11 [1,3,5,0,0,7,0,6,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step122719 : Forces 13 101 11 [1,3,5,10,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x65964c4a0a92731118a40c51862882942),(171,p 0x65964c4a0992731118a40c51862882942),(251,p 0x65964a4a0990730f14a40a51852882942),(164,p 0x32cb24a504c839878a520528c2944),(178,p 0xcb2a92941320e61e2948),(105,p 0xcb2a92941120e61a2948),(171,p 0x32caa4a50448398314a),(181,p 0x32caa4a50447398314a),(101,p 0x32ca64a50447398314a),(4,p 0xcb24a52447398314a),(177,p 0xcae4a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step196338 : Forces 13 101 12 [1,3,5,0,10,7,0,6,0,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step196339 : Forces 13 101 12 [1,3,5,11,10,7,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step196340 : Forces 13 101 12 [1,3,5,0,10,7,11,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step196341 : Forces 13 101 12 [1,3,5,0,10,7,0,6,11,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step285498 : Forces 13 101 13 [1,3,5,0,10,7,0,6,0,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step285499 : Forces 13 101 13 [1,3,5,12,10,7,0,6,0,11,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step366605 : Forces 13 101 14 [1,3,5,0,10,7,12,6,0,11,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step366606 : Forces 13 101 14 [1,3,5,13,10,7,12,6,0,11,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step366607 : Forces 13 101 14 [1,3,5,0,10,7,12,6,13,11,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step412930 : Forces 13 101 15 [1,3,5,0,10,7,12,6,0,11,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step412931 : Forces 13 101 15 [1,3,5,14,10,7,12,6,0,11,13,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step412932 : Forces 13 101 15 [1,3,5,0,10,7,12,6,14,11,13,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step366608 : Forces 13 101 14 [1,3,5,0,10,7,12,6,0,11,13,2] [] Required := by
  refine splitGap ?_ step412930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285500 : Forces 13 101 13 [1,3,5,0,10,7,12,6,0,11,0,2] [] Required := by
  refine splitGap ?_ step366605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366607⟩, True.intro⟩, step366608⟩, True.intro⟩
  decide +kernel

theorem step285501 : Forces 13 101 13 [1,3,5,0,10,7,0,6,12,11,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730839478c41862083102),(2308,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step285502 : Forces 13 101 13 [1,3,5,0,10,7,0,6,0,11,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step196342 : Forces 13 101 12 [1,3,5,0,10,7,0,6,0,11,0,2] [] Required := by
  refine splitGap ?_ step285498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285499⟩, True.intro⟩, True.intro⟩, step285500⟩, True.intro⟩, step285501⟩, True.intro⟩, step285502⟩, True.intro⟩
  decide +kernel

theorem step196343 : Forces 13 101 12 [1,3,5,0,10,7,0,6,0,0,11,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a0a92730839468c41862083102),(312,p 0x1964a4a0992730839468c41852082902),(625,p 0xcaa4a5044839858841842082102),(2188,p 0x5494a439ce)] ?_
  decide +kernel

theorem step122720 : Forces 13 101 11 [1,3,5,0,10,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step196338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196339⟩, True.intro⟩, True.intro⟩, step196340⟩, True.intro⟩, step196341⟩, step196342⟩, step196343⟩, True.intro⟩
  decide +kernel

theorem step122721 : Forces 13 101 11 [1,3,5,0,0,7,10,6,0,0,0,2] [] Required := by
  refine priced 10001 [(1053,p 0x32caa525025271e58841842082102),(526,p 0x195d325281a58841842082102),(1579,p 0x1955325281a2108),(526,p 0x65525291a2108)] ?_
  decide +kernel

theorem step122722 : Forces 13 101 11 [1,3,5,0,0,7,0,6,10,0,0,2] [] Required := by
  refine priced 10004 [(455,p 0x659314918a41524e62268c41862083102),(454,p 0x659294914a41320e61a58841842082102),(455,p 0xcaa52924473986922106),(1363,p 0x3252941ce7162108),(909,p 0xb94a50739c294a)] ?_
  decide +kernel

theorem step196344 : Forces 13 101 12 [1,3,5,0,0,7,0,6,0,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step196345 : Forces 13 101 12 [1,3,5,11,0,7,0,6,0,10,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step285503 : Forces 13 101 13 [1,3,5,0,11,7,0,6,0,10,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step285504 : Forces 13 101 13 [1,3,5,12,11,7,0,6,0,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step285505 : Forces 13 101 13 [1,3,5,0,11,7,12,6,0,10,0,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285506 : Forces 13 101 13 [1,3,5,0,11,7,0,6,12,10,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285507 : Forces 13 101 13 [1,3,5,0,11,7,0,6,0,10,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step196346 : Forces 13 101 12 [1,3,5,0,11,7,0,6,0,10,0,2] [] Required := by
  refine splitGap ?_ step285503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285504⟩, True.intro⟩, True.intro⟩, step285505⟩, True.intro⟩, step285506⟩, True.intro⟩, step285507⟩, True.intro⟩
  decide +kernel

theorem step196347 : Forces 13 101 12 [1,3,5,0,0,7,11,6,0,10,0,2] [] Required := by
  refine priced 10 [(2,p 0xc98b51529281e58841842082102),(1,p 0x18b5894a4294a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step196348 : Forces 13 101 12 [1,3,5,0,0,7,0,6,11,10,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51320e61a58841842082102),(1,p 0xc98b51120e61a58841842082102),(1,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step196349 : Forces 13 101 12 [1,3,5,0,0,7,0,6,0,10,11,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61a58841842082102),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step122723 : Forces 13 101 11 [1,3,5,0,0,7,0,6,0,10,0,2] [] Required := by
  refine splitGap ?_ step196344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196345⟩, step196346⟩, True.intro⟩, step196347⟩, True.intro⟩, step196348⟩, True.intro⟩, step196349⟩, True.intro⟩
  decide +kernel

theorem step122724 : Forces 13 101 11 [1,3,5,0,0,7,0,6,0,0,10,2] [] Required := by
  refine priced 2 [(1,p 0xa92948739c5922106),(1,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step67048 : Forces 13 101 10 [1,3,5,0,0,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step122718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122719⟩, step122720⟩, True.intro⟩, step122721⟩, True.intro⟩, step122722⟩, step122723⟩, step122724⟩, True.intro⟩
  decide +kernel

theorem step31665 : Forces 13 101 9 [1,3,5,0,0,7,0,6,0,0,0,2] [] Required := by
  refine advance 0 3 ?_ step67048
  decide +kernel

theorem step14318 : Forces 13 101 8 [1,3,5,0,0,7,0,6,0,0,0,2] [] Required := by
  refine advance 1 3 ?_ step31665
  decide +kernel

theorem step14319 : Forces 13 101 8 [1,3,5,0,0,0,7,6,0,0,0,2] [] Required := by
  refine priced 10000 [(227,p 0xcb2c94940a49c9a268a41852082902),(114,p 0xcb2a94940949c89e58a41852082902),(1136,p 0xcb2a94940949c89e58841842082102),(114,p 0x196494a479a58841842082102),(795,p 0x195494a47962108),(796,p 0x195494a4294a)] ?_
  decide +kernel

theorem step14320 : Forces 13 101 8 [1,3,5,0,0,0,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0xcb2629231482a9a268c41852082902),(417,p 0x19294a2279648841842082102),(1250,p 0x64a52879a294a)] ?_
  decide +kernel

theorem step14321 : Forces 13 101 8 [1,3,5,0,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0xc98b51931282a9a268a41852082902),(139,p 0xc98b51529282289a58841842082102),(1250,p 0xc98b51529282279a58841842082102),(139,p 0xc98b51529282279a48841842082102),(833,p 0x18b5894a479a294a),(1944,p 0x79a294a),(278,p 0x1a294a)] ?_
  decide +kernel

theorem step14322 : Forces 13 101 8 [1,3,5,0,0,0,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6773 : Forces 13 101 7 [1,3,5,0,0,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step14315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14316⟩, step14317⟩, step14318⟩, step14319⟩, True.intro⟩, step14320⟩, step14321⟩, step14322⟩, True.intro⟩
  decide +kernel

theorem step14323 : Forces 13 101 8 [1,3,5,0,0,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a278a41852082902),(1,p 0x1964c5249a689e68841842082102),(1,p 0x64c5289a279a2908)] ?_
  decide +kernel

theorem step14324 : Forces 13 101 8 [1,3,5,7,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb262926554d118a40c51862882942),(171,p 0xcb262926534d118a40c51862882942),(251,p 0xcb2629255344f14a40a51852882942),(164,p 0x6593149269a278a520528c2944),(178,p 0x1964a5249a689e2948),(105,p 0x1964a5249a289a2948),(171,p 0x6592949268a2314a),(181,p 0x65929492689e314a),(101,p 0x19314a2689e314a),(4,p 0x19314a2289e314a),(177,p 0x192d4a2289e314a),(321,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step14325 : Forces 13 101 8 [1,3,5,0,7,0,0,0,6,0,0,2] [] Required := by
  refine priced 10004 [(30,p 0xcb262926554c831478c41862083102),(59,p 0xcb262926554c831468c41852082902),(447,p 0xcb262925554c831468c41852082902),(59,p 0xcb262925554c831468a41852082902),(447,p 0xcb2629255344731468a41852082902),(1785,p 0x64a52889e318c),(149,p 0x294a1e318c)] ?_
  decide +kernel

theorem step14326 : Forces 13 101 8 [1,3,5,0,0,7,0,0,6,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step122725 : Forces 13 101 11 [1,3,5,0,0,0,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step122726 : Forces 13 101 11 [1,3,5,10,0,0,7,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step122727 : Forces 13 101 11 [1,3,5,0,10,0,7,0,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c731468a41852082902),(555,p 0x65931492a4a0e4c731468a41852082902),(1667,p 0xc94a508420318c)] ?_
  decide +kernel

theorem step196350 : Forces 13 101 12 [1,3,5,0,0,10,7,0,6,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step196351 : Forces 13 101 12 [1,3,5,11,0,10,7,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262924c941c420c3c52902946),(1,p 0xcb252924c941c420c3c52902946)] ?_
  decide +kernel

theorem step285508 : Forces 13 101 13 [1,3,5,0,11,10,7,0,6,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step285509 : Forces 13 101 13 [1,3,5,12,11,10,7,0,6,0,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step285510 : Forces 13 101 13 [1,3,5,0,11,10,7,12,6,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x6552949122106)] ?_
  decide +kernel

theorem step366609 : Forces 13 101 14 [1,3,5,0,11,10,7,0,6,12,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step366610 : Forces 13 101 14 [1,3,5,13,11,10,7,0,6,12,0,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step366611 : Forces 13 101 14 [1,3,5,0,11,10,7,13,6,12,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902)] ?_
  decide +kernel

theorem step412933 : Forces 13 101 15 [1,3,5,0,11,10,7,0,6,12,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step412934 : Forces 13 101 15 [1,3,5,14,11,10,7,0,6,12,13,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step412935 : Forces 13 101 15 [1,3,5,0,11,10,7,14,6,12,13,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step366612 : Forces 13 101 14 [1,3,5,0,11,10,7,0,6,12,13,2] [] Required := by
  refine splitGap ?_ step412933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285511 : Forces 13 101 13 [1,3,5,0,11,10,7,0,6,12,0,2] [] Required := by
  refine splitGap ?_ step366609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366611⟩, True.intro⟩, True.intro⟩, step366612⟩, True.intro⟩
  decide +kernel

theorem step285512 : Forces 13 101 13 [1,3,5,0,11,10,7,0,6,0,12,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step196352 : Forces 13 101 12 [1,3,5,0,11,10,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step285508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285510⟩, True.intro⟩, step285511⟩, step285512⟩, True.intro⟩
  decide +kernel

theorem step196353 : Forces 13 101 12 [1,3,5,0,0,10,7,11,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step196354 : Forces 13 101 12 [1,3,5,0,0,10,7,0,6,11,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step196355 : Forces 13 101 12 [1,3,5,0,0,10,7,0,6,0,11,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step122728 : Forces 13 101 11 [1,3,5,0,0,10,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step196350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196351⟩, step196352⟩, True.intro⟩, True.intro⟩, step196353⟩, True.intro⟩, step196354⟩, step196355⟩, True.intro⟩
  decide +kernel

theorem step122729 : Forces 13 101 11 [1,3,5,0,0,0,7,10,6,0,0,2] [] Required := by
  refine priced 10002 [(536,p 0x32c98a48a52089e58a41852082902),(357,p 0x1954a52489e58a41842082102),(536,p 0x65529491e5922106),(1964,p 0x1954a5247962108),(536,p 0x64a5286962108)] ?_
  decide +kernel

theorem step122730 : Forces 13 101 11 [1,3,5,0,0,0,7,0,6,10,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254941c89e68a41852082902),(1250,p 0x64c5a862d254941c89e58841842082102)] ?_
  decide +kernel

theorem step122731 : Forces 13 101 11 [1,3,5,0,0,0,7,0,6,0,10,2] [] Required := by
  refine priced 2 [(1,p 0x529421081a5922106),(1,p 0x529421081a294a)] ?_
  decide +kernel

theorem step67049 : Forces 13 101 10 [1,3,5,0,0,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step122725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122726⟩, step122727⟩, step122728⟩, True.intro⟩, step122729⟩, True.intro⟩, step122730⟩, step122731⟩, True.intro⟩
  decide +kernel

theorem step31666 : Forces 13 101 9 [1,3,5,0,0,0,7,0,6,0,0,2] [] Required := by
  refine advance 0 3 ?_ step67049
  decide +kernel

theorem step14327 : Forces 13 101 8 [1,3,5,0,0,0,7,0,6,0,0,2] [] Required := by
  refine advance 1 3 ?_ step31666
  decide +kernel

theorem step14328 : Forces 13 101 8 [1,3,5,0,0,0,0,7,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0xcb2629231482a9a268c41852082902),(417,p 0x19294a2279648841842082102),(1250,p 0x64a52879a294a)] ?_
  decide +kernel

theorem step14329 : Forces 13 101 8 [1,3,5,0,0,0,0,0,6,7,0,2] [] Required := by
  refine priced 10002 [(714,p 0xc98b50c5a4aa689e68a41852082902),(715,p 0xc98b50c5a4aa689e58841842082102),(1428,p 0x2d6b2279a294a)] ?_
  decide +kernel

theorem step14330 : Forces 13 101 8 [1,3,5,0,0,0,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step6774 : Forces 13 101 7 [1,3,5,0,0,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step14323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14324⟩, step14325⟩, step14326⟩, step14327⟩, step14328⟩, True.intro⟩, step14329⟩, step14330⟩, True.intro⟩
  decide +kernel

theorem step6775 : Forces 13 101 7 [1,3,5,0,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a9a279a58841842082102),(1,p 0xb5ac9a279a294a),(1,p 0x9a279a294a)] ?_
  decide +kernel

theorem step6776 : Forces 13 101 7 [1,3,5,0,0,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step6777 : Forces 13 101 7 [1,3,0,5,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step6778 : Forces 13 101 7 [1,3,6,5,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x196596554d118a40c51862882942),(171,p 0x196596534d118a40c51862882942),(251,p 0x1965955344f14a40a51852882942),(164,p 0xcb2ca69a278a520528c2944),(178,p 0x32caa9a689e2948),(105,p 0x32caa9a289a2948),(171,p 0xcb2aa68a2314a),(181,p 0xcb2aa689e314a),(101,p 0xcb29a689e314a),(4,p 0xcb29a289e314a),(177,p 0xcae9a289e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step14331 : Forces 13 101 8 [1,3,0,5,6,0,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196596534c831439882c518828c2),(1,p 0x196594d3447314318824418820c2),(1,p 0xcb29a689e318a1c318818c2)] ?_
  decide +kernel

theorem step14332 : Forces 13 101 8 [1,3,7,5,6,0,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step14333 : Forces 13 101 8 [1,3,0,5,6,7,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(588,p 0xcb2cb2a92730839441c834618830c2),(294,p 0xcb2caa990730839439c834518828c2),(589,p 0xcae9a239ce),(294,p 0xcaa9a239ce),(294,p 0x195494a439ce),(294,p 0xcaa4a52)] ?_
  decide +kernel

theorem step31667 : Forces 13 101 9 [1,3,0,5,6,0,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31668 : Forces 13 101 9 [1,3,8,5,6,0,7,0,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31669 : Forces 13 101 9 [1,3,0,5,6,8,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(625,p 0x659655290712830841442083c618830c2),(313,p 0x196594c941c420c24418820c2),(2187,p 0x32aa64210)] ?_
  decide +kernel

theorem step31670 : Forces 13 101 9 [1,3,0,5,6,0,7,8,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65964c4a0524e44831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67050 : Forces 13 101 10 [1,3,0,5,6,0,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67051 : Forces 13 101 10 [1,3,9,5,6,0,7,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step67052 : Forces 13 101 10 [1,3,0,5,6,9,7,0,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step67053 : Forces 13 101 10 [1,3,0,5,6,0,7,9,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step122732 : Forces 13 101 11 [1,3,0,5,6,0,7,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122733 : Forces 13 101 11 [1,3,10,5,6,0,7,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step122734 : Forces 13 101 11 [1,3,0,5,6,10,7,0,8,9,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step122735 : Forces 13 101 11 [1,3,0,5,6,0,7,10,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step366613 : Forces 13 101 14 [1,3,0,5,6,0,7,0,8,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366614 : Forces 13 101 14 [1,3,13,5,6,0,7,0,8,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366615 : Forces 13 101 14 [1,3,0,5,6,13,7,0,8,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step366616 : Forces 13 101 14 [1,3,0,5,6,0,7,13,8,9,10,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step285513 : Forces 13 101 13 [1,3,0,5,6,0,7,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step366613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366614⟩, True.intro⟩, True.intro⟩, step366615⟩, True.intro⟩, step366616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196356 : Forces 13 101 12 [1,3,0,5,6,0,7,0,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step285513
  decide +kernel

theorem step122736 : Forces 13 101 11 [1,3,0,5,6,0,7,0,8,9,10,2] [] Required := by
  refine advance 3 5 ?_ step196356
  decide +kernel

theorem step67054 : Forces 13 101 10 [1,3,0,5,6,0,7,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step122732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122733⟩, True.intro⟩, True.intro⟩, step122734⟩, True.intro⟩, step122735⟩, True.intro⟩, True.intro⟩, step122736⟩, True.intro⟩
  decide +kernel

theorem step67055 : Forces 13 101 10 [1,3,0,5,6,0,7,0,8,0,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31671 : Forces 13 101 9 [1,3,0,5,6,0,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67051⟩, True.intro⟩, True.intro⟩, step67052⟩, True.intro⟩, step67053⟩, True.intro⟩, step67054⟩, step67055⟩, True.intro⟩
  decide +kernel

theorem step67056 : Forces 13 101 10 [1,3,0,5,6,0,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67057 : Forces 13 101 10 [1,3,9,5,6,0,7,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step67058 : Forces 13 101 10 [1,3,0,5,6,9,7,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step67059 : Forces 13 101 10 [1,3,0,5,6,0,7,9,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step122737 : Forces 13 101 11 [1,3,0,5,6,0,7,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122738 : Forces 13 101 11 [1,3,10,5,6,0,7,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step122739 : Forces 13 101 11 [1,3,0,5,6,10,7,0,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step122740 : Forces 13 101 11 [1,3,0,5,6,0,7,10,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step366617 : Forces 13 101 14 [1,3,0,5,6,0,7,0,9,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366618 : Forces 13 101 14 [1,3,13,5,6,0,7,0,9,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step366619 : Forces 13 101 14 [1,3,0,5,6,13,7,0,9,8,10,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step366620 : Forces 13 101 14 [1,3,0,5,6,0,7,13,9,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step285514 : Forces 13 101 13 [1,3,0,5,6,0,7,0,9,8,10,2] [] Required := by
  refine splitGap ?_ step366617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366618⟩, True.intro⟩, True.intro⟩, step366619⟩, True.intro⟩, step366620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196357 : Forces 13 101 12 [1,3,0,5,6,0,7,0,9,8,10,2] [] Required := by
  refine advance 10 12 ?_ step285514
  decide +kernel

theorem step122741 : Forces 13 101 11 [1,3,0,5,6,0,7,0,9,8,10,2] [] Required := by
  refine advance 3 5 ?_ step196357
  decide +kernel

theorem step67060 : Forces 13 101 10 [1,3,0,5,6,0,7,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step122737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122738⟩, True.intro⟩, True.intro⟩, step122739⟩, True.intro⟩, step122740⟩, True.intro⟩, True.intro⟩, step122741⟩, True.intro⟩
  decide +kernel

theorem step67061 : Forces 13 101 10 [1,3,0,5,6,0,7,0,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31672 : Forces 13 101 9 [1,3,0,5,6,0,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67057⟩, True.intro⟩, True.intro⟩, step67058⟩, True.intro⟩, step67059⟩, step67060⟩, True.intro⟩, step67061⟩, True.intro⟩
  decide +kernel

theorem step67062 : Forces 13 101 10 [1,3,0,5,6,0,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67063 : Forces 13 101 10 [1,3,9,5,6,0,7,0,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step67064 : Forces 13 101 10 [1,3,0,5,6,9,7,0,0,0,8,2] [] Required := by
  refine priced 9997 [(392,p 0x196592907128309414420834618830c2),(588,p 0xcb2a928388418420a2c518828c2),(785,p 0xaa64210),(392,p 0x2a4a52),(784,p 0x5294)] ?_
  decide +kernel

theorem step285515 : Forces 13 101 13 [1,3,0,5,6,0,7,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step285516 : Forces 13 101 13 [1,3,12,5,6,0,7,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step285517 : Forces 13 101 13 [1,3,0,5,6,12,7,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step366621 : Forces 13 101 14 [1,3,0,5,6,0,7,9,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366622 : Forces 13 101 14 [1,3,13,5,6,0,7,9,12,0,8,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step412936 : Forces 13 101 15 [1,3,0,5,6,13,7,9,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412937 : Forces 13 101 15 [1,3,14,5,6,13,7,9,12,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step412938 : Forces 13 101 15 [1,3,0,5,6,13,7,9,12,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step366623 : Forces 13 101 14 [1,3,0,5,6,13,7,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step412936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366624 : Forces 13 101 14 [1,3,0,5,6,0,7,9,12,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step285518 : Forces 13 101 13 [1,3,0,5,6,0,7,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step366621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366622⟩, True.intro⟩, True.intro⟩, step366623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366625 : Forces 13 101 14 [1,3,0,5,6,0,7,9,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366626 : Forces 13 101 14 [1,3,13,5,6,0,7,9,0,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366627 : Forces 13 101 14 [1,3,0,5,6,13,7,9,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step366628 : Forces 13 101 14 [1,3,0,5,6,0,7,9,13,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step285519 : Forces 13 101 13 [1,3,0,5,6,0,7,9,0,12,8,2] [] Required := by
  refine splitGap ?_ step366625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366626⟩, True.intro⟩, True.intro⟩, step366627⟩, True.intro⟩, True.intro⟩, step366628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196358 : Forces 13 101 12 [1,3,0,5,6,0,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step285515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285516⟩, True.intro⟩, True.intro⟩, step285517⟩, True.intro⟩, True.intro⟩, step285518⟩, step285519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122742 : Forces 13 101 11 [1,3,0,5,6,0,7,9,0,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196358
  decide +kernel

theorem step67065 : Forces 13 101 10 [1,3,0,5,6,0,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122742
  decide +kernel

theorem step285520 : Forces 13 101 13 [1,3,0,5,6,0,7,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285521 : Forces 13 101 13 [1,3,12,5,6,0,7,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285522 : Forces 13 101 13 [1,3,0,5,6,12,7,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step366629 : Forces 13 101 14 [1,3,0,5,6,0,7,12,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366630 : Forces 13 101 14 [1,3,13,5,6,0,7,12,9,0,8,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step366631 : Forces 13 101 14 [1,3,0,5,6,13,7,12,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step366632 : Forces 13 101 14 [1,3,0,5,6,0,7,12,9,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step285523 : Forces 13 101 13 [1,3,0,5,6,0,7,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step366629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366630⟩, True.intro⟩, True.intro⟩, step366631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366633 : Forces 13 101 14 [1,3,0,5,6,0,7,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366634 : Forces 13 101 14 [1,3,13,5,6,0,7,0,9,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366635 : Forces 13 101 14 [1,3,0,5,6,13,7,0,9,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step366636 : Forces 13 101 14 [1,3,0,5,6,0,7,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step285524 : Forces 13 101 13 [1,3,0,5,6,0,7,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step366633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366634⟩, True.intro⟩, True.intro⟩, step366635⟩, True.intro⟩, step366636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196359 : Forces 13 101 12 [1,3,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step285520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285521⟩, True.intro⟩, True.intro⟩, step285522⟩, True.intro⟩, step285523⟩, True.intro⟩, step285524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122743 : Forces 13 101 11 [1,3,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196359
  decide +kernel

theorem step67066 : Forces 13 101 10 [1,3,0,5,6,0,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122743
  decide +kernel

theorem step285525 : Forces 13 101 13 [1,3,0,5,6,0,7,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285526 : Forces 13 101 13 [1,3,12,5,6,0,7,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285527 : Forces 13 101 13 [1,3,0,5,6,12,7,0,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step285528 : Forces 13 101 13 [1,3,0,5,6,0,7,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step366637 : Forces 13 101 14 [1,3,0,5,6,0,7,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366638 : Forces 13 101 14 [1,3,13,5,6,0,7,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366639 : Forces 13 101 14 [1,3,0,5,6,13,7,0,12,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step412939 : Forces 13 101 15 [1,3,0,5,6,0,7,13,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412940 : Forces 13 101 15 [1,3,14,5,6,0,7,13,12,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step412941 : Forces 13 101 15 [1,3,0,5,6,14,7,13,12,9,8,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step366640 : Forces 13 101 14 [1,3,0,5,6,0,7,13,12,9,8,2] [] Required := by
  refine splitGap ?_ step412939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412940⟩, True.intro⟩, True.intro⟩, step412941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285529 : Forces 13 101 13 [1,3,0,5,6,0,7,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step366637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366638⟩, True.intro⟩, True.intro⟩, step366639⟩, True.intro⟩, step366640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196360 : Forces 13 101 12 [1,3,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step285525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285526⟩, True.intro⟩, True.intro⟩, step285527⟩, True.intro⟩, step285528⟩, step285529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122744 : Forces 13 101 11 [1,3,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step196360
  decide +kernel

theorem step67067 : Forces 13 101 10 [1,3,0,5,6,0,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step122744
  decide +kernel

theorem step31673 : Forces 13 101 9 [1,3,0,5,6,0,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67063⟩, True.intro⟩, True.intro⟩, step67064⟩, True.intro⟩, step67065⟩, step67066⟩, step67067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14334 : Forces 13 101 8 [1,3,0,5,6,0,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31668⟩, True.intro⟩, True.intro⟩, step31669⟩, True.intro⟩, step31670⟩, step31671⟩, step31672⟩, step31673⟩, True.intro⟩
  decide +kernel

end Pure13L101
