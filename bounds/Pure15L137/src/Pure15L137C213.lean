import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6250 : Forces 15 137 11 [1,3,9,0,0,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step6251 : Forces 15 137 11 [1,3,9,10,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(71,p 0x1d74e5a8cae520e4d11ca40c51862883142),(638,p 0x1d74e5a8cae520e4d11ca40c51852882942),(71,p 0x1d74e5a8baa520e4d11ca40c51852882942),(142,p 0x3ac96b5154c941c7962948),(355,p 0x3ab96b5154c941c7962948),(71,p 0x3ab96b51544841c7962948),(70,p 0x3ab96b51521081e294a),(71,p 0x3ab96b51321081e294a)] ?_
  decide +kernel

theorem step14530 : Forces 15 137 12 [1,3,9,0,10,0,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step14531 : Forces 15 137 12 [1,3,9,11,10,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step14532 : Forces 15 137 12 [1,3,9,0,10,11,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14533 : Forces 15 137 12 [1,3,9,0,10,0,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d45ca4a0524e44831468a41852082902),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step14534 : Forces 15 137 12 [1,3,9,0,10,0,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step14535 : Forces 15 137 12 [1,3,9,0,10,0,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0xe9cc58e628cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step14536 : Forces 15 137 12 [1,3,9,0,10,0,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8baa520e44731468a41852082902),(477,p 0xb5acaa6420e3c63142108),(952,p 0x2d6b2a42103c63142108)] ?_
  decide +kernel

theorem step6252 : Forces 15 137 11 [1,3,9,0,10,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14531⟩, True.intro⟩, step14532⟩, True.intro⟩, step14533⟩, step14534⟩, True.intro⟩, step14535⟩, step14536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14537 : Forces 15 137 12 [1,3,9,0,0,10,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step14538 : Forces 15 137 12 [1,3,9,11,0,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0xeba72d46572d071483111ca40c51862883142),(732,p 0xeae5ad455321071a2948),(243,p 0xeae5ad455121071a2948),(732,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step14539 : Forces 15 137 12 [1,3,9,0,11,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14540 : Forces 15 137 12 [1,3,9,0,0,10,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step14541 : Forces 15 137 12 [1,3,9,0,0,10,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step14542 : Forces 15 137 12 [1,3,9,0,0,10,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0xe9cc58e628cae520e25062278c41852082902),(179,p 0xe9cc58e628baa4a0e21061e68a41842082102),(178,p 0x731855121071a2108),(715,p 0x63185512107162108)] ?_
  decide +kernel

theorem step14543 : Forces 15 137 12 [1,3,9,0,0,10,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6253 : Forces 15 137 11 [1,3,9,0,0,10,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14538⟩, step14539⟩, True.intro⟩, True.intro⟩, step14540⟩, step14541⟩, True.intro⟩, step14542⟩, step14543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14544 : Forces 15 137 12 [1,3,9,0,0,0,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c9a278c41852082902),(2,p 0x1d74b5a8b94940949c89e68841842082102),(2,p 0x3a5ad65494a079a2108)] ?_
  decide +kernel

theorem step14545 : Forces 15 137 12 [1,3,9,11,0,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xeba6ad45ca4a0524e44f18a40a51852882942),(1,p 0xeae5ad45494a089a2948),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step14546 : Forces 15 137 12 [1,3,9,0,11,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(625,p 0xeba72d45cb4a0524e4c831468a41852082902),(313,p 0xeba72d45ca4a0524e4c831468a41852082902),(312,p 0xeb25ad454a4a04a4e44731458841842082102),(313,p 0x18c6094a4318c),(624,p 0x318c)] ?_
  decide +kernel

theorem step14547 : Forces 15 137 12 [1,3,9,0,0,11,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step14548 : Forces 15 137 12 [1,3,9,0,0,0,8,10,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(278,p 0xeba72d4316916b40b59caa268a41852082902),(1389,p 0x3ac96b50b5a489a58841842082102),(555,p 0x1d5cb5a87962108)] ?_
  decide +kernel

theorem step14549 : Forces 15 137 12 [1,3,9,0,0,0,8,10,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96940a49c9a268a41852082902)] ?_
  decide +kernel

theorem step14550 : Forces 15 137 12 [1,3,9,0,0,0,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6254 : Forces 15 137 11 [1,3,9,0,0,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14545⟩, step14546⟩, step14547⟩, True.intro⟩, True.intro⟩, step14548⟩, True.intro⟩, step14549⟩, step14550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6255 : Forces 15 137 11 [1,3,9,0,0,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884206962108)] ?_
  decide +kernel

theorem step6256 : Forces 15 137 11 [1,3,9,0,0,0,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1d398b1cc5195ca41c9a278a41852082902),(1,p 0x63184c84207962108)] ?_
  decide +kernel

theorem step6257 : Forces 15 137 11 [1,3,9,0,0,0,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 9997 [(847,p 0xe9cb51754a41c8a268a41852082902),(170,p 0x325ad455121071e5922106),(169,p 0x5ad655121071e5922106),(170,p 0x16b59544841c7962108),(1017,p 0x16b59344841c7962108),(169,p 0x5ad64c84207962108),(339,p 0x16b5894a47962108)] ?_
  decide +kernel

theorem step2599 : Forces 15 137 10 [1,3,9,0,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6251⟩, step6252⟩, step6253⟩, True.intro⟩, step6254⟩, step6255⟩, True.intro⟩, step6256⟩, step6257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6258 : Forces 15 137 11 [1,3,0,9,0,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a2394834518828c2),(2,p 0x3ae96b51754941c89e314824418820c2),(2,p 0x3a5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6259 : Forces 15 137 11 [1,3,10,9,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(71,p 0x1d74e5a8cae520e4d11ca40c51862883142),(638,p 0x1d74e5a8cae520e4d11ca40c51852882942),(71,p 0x1d74e5a8baa520e4d11ca40c51852882942),(142,p 0x3ac96b5154c941c7962948),(355,p 0x3ab96b5154c941c7962948),(71,p 0x3ab96b51544841c7962948),(70,p 0x3ab96b51521081e294a),(71,p 0x3ab96b51321081e294a)] ?_
  decide +kernel

theorem step6260 : Forces 15 137 11 [1,3,0,9,10,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step14551 : Forces 15 137 12 [1,3,0,9,0,10,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14552 : Forces 15 137 12 [1,3,11,9,0,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(488,p 0xeba72d46572d071483111ca40c51862883142),(732,p 0xeae5ad455321071a2948),(243,p 0xeae5ad455121071a2948),(732,p 0x3ab96b51544841c294a)] ?_
  decide +kernel

theorem step14553 : Forces 15 137 12 [1,3,0,9,11,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step25854 : Forces 15 137 13 [1,3,0,9,0,10,8,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25855 : Forces 15 137 13 [1,3,12,9,0,10,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x75d396a2e5a5029271493111ca40c51852882942),(299,p 0xeb25ad454a4a0314a),(298,p 0x3ac96b50a4a4314a),(299,p 0x3ab96b50a4a4314a),(149,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step25856 : Forces 15 137 13 [1,3,0,9,12,10,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(454,p 0x1d74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step25857 : Forces 15 137 13 [1,3,0,9,0,10,8,11,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step25858 : Forces 15 137 13 [1,3,0,9,0,10,8,11,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25859 : Forces 15 137 13 [1,3,0,9,0,10,8,11,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14554 : Forces 15 137 12 [1,3,0,9,0,10,8,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25855⟩, True.intro⟩, step25856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25857⟩, True.intro⟩, step25858⟩, step25859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25860 : Forces 15 137 13 [1,3,0,9,0,10,8,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25861 : Forces 15 137 13 [1,3,12,9,0,10,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51321071a2948)] ?_
  decide +kernel

theorem step25862 : Forces 15 137 13 [1,3,0,9,12,10,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25863 : Forces 15 137 13 [1,3,0,9,0,10,8,12,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25864 : Forces 15 137 13 [1,3,0,9,0,10,8,0,11,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step25865 : Forces 15 137 13 [1,3,0,9,0,10,8,0,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14555 : Forces 15 137 12 [1,3,0,9,0,10,8,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25861⟩, True.intro⟩, step25862⟩, True.intro⟩, True.intro⟩, step25863⟩, True.intro⟩, True.intro⟩, step25864⟩, step25865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14556 : Forces 15 137 12 [1,3,0,9,0,10,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 5000 [(45,p 0xe9cc58e628eae5a0e290622394834618830c2),(374,p 0xe9cc58e628cae520e250622394834518828c2),(90,p 0xe9cc58c628baa4a0e21061a294824418820c2),(30,p 0x1cc6154c841c294a24418820c2)] ?_
  decide +kernel

theorem step14557 : Forces 15 137 12 [1,3,0,9,0,10,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6261 : Forces 15 137 11 [1,3,0,9,0,10,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14552⟩, True.intro⟩, step14553⟩, True.intro⟩, True.intro⟩, step14554⟩, step14555⟩, True.intro⟩, step14556⟩, step14557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6262 : Forces 15 137 11 [1,3,0,9,0,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8c96940a49caa239482c518828c2),(1,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d74e5a8b94940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step14558 : Forces 15 137 12 [1,3,0,9,0,0,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14559 : Forces 15 137 12 [1,3,11,9,0,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0xeba62d42d692a4a0e44f18a40a51852882942),(715,p 0x1d64b5a85ad254941c79a2948),(714,p 0x1d5cb5a85ad24c841c79a2948)] ?_
  decide +kernel

theorem step14560 : Forces 15 137 12 [1,3,0,9,11,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xeba72d439692e5a0e549314418834618830c2),(151,p 0xeba72d431692e520e4c831439882c518828c2),(303,p 0xeba72d431692a520e4c831439882c518828c2),(455,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step25866 : Forces 15 137 13 [1,3,0,9,0,11,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25867 : Forces 15 137 13 [1,3,12,9,0,11,8,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25868 : Forces 15 137 13 [1,3,0,9,12,11,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25869 : Forces 15 137 13 [1,3,0,9,0,11,8,12,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25870 : Forces 15 137 13 [1,3,0,9,0,11,8,0,10,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25871 : Forces 15 137 13 [1,3,0,9,0,11,8,0,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14561 : Forces 15 137 12 [1,3,0,9,0,11,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25867⟩, True.intro⟩, step25868⟩, True.intro⟩, True.intro⟩, step25869⟩, True.intro⟩, True.intro⟩, step25870⟩, step25871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14562 : Forces 15 137 12 [1,3,0,9,0,0,8,11,10,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0x75d396a18b48b5a0aa239482c518828c2),(2,p 0x3ae9ab50b5a4aa239482c518828c2),(3,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step14563 : Forces 15 137 12 [1,3,0,9,0,0,8,0,10,6,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step14564 : Forces 15 137 12 [1,3,0,9,0,0,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6263 : Forces 15 137 11 [1,3,0,9,0,0,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14559⟩, True.intro⟩, step14560⟩, step14561⟩, True.intro⟩, step14562⟩, True.intro⟩, True.intro⟩, step14563⟩, step14564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6264 : Forces 15 137 11 [1,3,0,9,0,0,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(159,p 0x1d398b1cc5195cb41caa2394834518828c2),(555,p 0x1d398b1cc5195ca41c9a2394834518828c2),(159,p 0x1d398b1cc5175ca41c99e39482c518828c2),(159,p 0x1d398b18c51754941c89e294824418820c2),(79,p 0x3a631655121071e294a24418820c2)] ?_
  decide +kernel

theorem step14565 : Forces 15 137 12 [1,3,0,9,0,0,8,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14566 : Forces 15 137 12 [1,3,11,9,0,0,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14567 : Forces 15 137 12 [1,3,0,9,11,0,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8cae520e4c8314398834518828c2),(1,p 0x74e5a8baa520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step25872 : Forces 15 137 13 [1,3,0,9,0,11,8,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25873 : Forces 15 137 13 [1,3,12,9,0,11,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25874 : Forces 15 137 13 [1,3,0,9,12,11,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step33522 : Forces 15 137 14 [1,3,0,9,0,11,8,12,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33523 : Forces 15 137 14 [1,3,13,9,0,11,8,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33524 : Forces 15 137 14 [1,3,0,9,13,11,8,12,0,6,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33525 : Forces 15 137 14 [1,3,0,9,0,11,8,12,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33526 : Forces 15 137 14 [1,3,0,9,0,11,8,12,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25875 : Forces 15 137 13 [1,3,0,9,0,11,8,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33523⟩, True.intro⟩, step33524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33525⟩, True.intro⟩, step33526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33527 : Forces 15 137 14 [1,3,0,9,0,11,8,0,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33528 : Forces 15 137 14 [1,3,13,9,0,11,8,0,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33529 : Forces 15 137 14 [1,3,0,9,13,11,8,0,12,6,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step37644 : Forces 15 137 15 [1,3,0,9,0,11,8,13,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37645 : Forces 15 137 15 [1,3,14,9,0,11,8,13,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37646 : Forces 15 137 15 [1,3,0,9,14,11,8,13,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step37647 : Forces 15 137 15 [1,3,0,9,0,11,8,13,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step33530 : Forces 15 137 14 [1,3,0,9,0,11,8,13,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37645⟩, True.intro⟩, step37646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33531 : Forces 15 137 14 [1,3,0,9,0,11,8,0,12,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25876 : Forces 15 137 13 [1,3,0,9,0,11,8,0,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33528⟩, True.intro⟩, step33529⟩, True.intro⟩, True.intro⟩, step33530⟩, True.intro⟩, True.intro⟩, step33531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25877 : Forces 15 137 13 [1,3,0,9,0,11,8,0,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14568 : Forces 15 137 12 [1,3,0,9,0,11,8,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25873⟩, True.intro⟩, step25874⟩, True.intro⟩, True.intro⟩, step25875⟩, step25876⟩, True.intro⟩, step25877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25878 : Forces 15 137 13 [1,3,0,9,0,0,8,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step25879 : Forces 15 137 13 [1,3,12,9,0,0,8,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25880 : Forces 15 137 13 [1,3,0,9,12,0,8,11,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33532 : Forces 15 137 14 [1,3,0,9,0,12,8,11,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33533 : Forces 15 137 14 [1,3,13,9,0,12,8,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33534 : Forces 15 137 14 [1,3,0,9,13,12,8,11,0,6,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33535 : Forces 15 137 14 [1,3,0,9,0,12,8,11,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33536 : Forces 15 137 14 [1,3,0,9,0,12,8,11,0,6,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step25881 : Forces 15 137 13 [1,3,0,9,0,12,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33533⟩, True.intro⟩, step33534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33535⟩, True.intro⟩, step33536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25882 : Forces 15 137 13 [1,3,0,9,0,0,8,11,12,6,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d396a18b48b5a0aa239482c518828c2),(454,p 0xe9cb50b5a49a239482c518828c2),(303,p 0x64b5a889a294824418820c2)] ?_
  decide +kernel

theorem step25883 : Forces 15 137 13 [1,3,0,9,0,0,8,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14569 : Forces 15 137 12 [1,3,0,9,0,0,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25879⟩, True.intro⟩, step25880⟩, step25881⟩, True.intro⟩, True.intro⟩, step25882⟩, True.intro⟩, step25883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14570 : Forces 15 137 12 [1,3,0,9,0,0,8,0,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14571 : Forces 15 137 12 [1,3,0,9,0,0,8,0,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6265 : Forces 15 137 11 [1,3,0,9,0,0,8,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14566⟩, True.intro⟩, step14567⟩, step14568⟩, True.intro⟩, step14569⟩, step14570⟩, True.intro⟩, step14571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2600 : Forces 15 137 10 [1,3,0,9,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6259⟩, True.intro⟩, step6260⟩, step6261⟩, True.intro⟩, step6262⟩, step6263⟩, True.intro⟩, step6264⟩, step6265⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
