import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25160 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step25161 : Forces 17 181 12 [1,3,9,11,0,0,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step25162 : Forces 17 181 12 [1,3,9,0,11,0,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x10c283588505a8db2620e54a31488e41872083902),(571,p 0x10c283586cc5a8caa520e44831468a41852082902),(572,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step82722 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,6,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step82723 : Forces 17 181 15 [1,3,9,14,0,11,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step82724 : Forces 17 181 15 [1,3,9,0,14,11,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9995 [(76,p 0x86141ac4282d46d9310716830a41488e41872083902),(458,p 0x86141ac3a6ad4657290714830841478c41862083102),(229,p 0x86141ac366ad4655290712830841468a41852082902),(687,p 0x216cd6b0c96b51544841c2108),(153,p 0x39ce264210)] ?_
  decide +kernel

theorem step103839 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103840 : Forces 17 181 16 [1,3,9,15,0,11,10,14,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step103841 : Forces 17 181 16 [1,3,9,0,15,11,10,14,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(330,p 0x430a0d621416a366250312714930a49488e41872083902),(219,p 0x218506b0d9ab5192d2814938a49878c41852082902),(220,p 0x218506b0d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step103842 : Forces 17 181 16 [1,3,9,0,0,11,10,14,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103843 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103844 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(26,p 0x42839a41cc4282d474d4a0624e31262a88e41872083902),(53,p 0x42839a41cc4282d46cc4a05a4e29262688e41872083902),(131,p 0x42839a41cc4282d46cc4a05a4e29262278e41862083102),(735,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(52,p 0x84e734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step130912 : Forces 17 181 17 [1,3,9,0,0,11,10,14,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130913 : Forces 17 181 17 [1,3,9,16,0,11,10,14,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 10000 [(341,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(682,p 0x84d6b0c98b51529281a2948),(113,p 0x84d6b0c98b51525281a2948),(682,p 0x74d6b0c96b51525281a2948),(568,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step156964 : Forces 17 181 18 [1,3,9,0,16,11,10,14,0,6,0,8,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156965 : Forces 17 181 18 [1,3,9,17,16,11,10,14,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step156966 : Forces 17 181 18 [1,3,9,0,16,11,10,14,17,6,0,8,0,15,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step156967 : Forces 17 181 18 [1,3,9,0,16,11,10,14,0,6,17,8,0,15,5,2] [] Required := by
  refine priced 10007 [(556,p 0x8506b0835641aa366250312714930949488e41872083902),(555,p 0x1ad68a4a42108)] ?_
  decide +kernel

theorem step156968 : Forces 17 181 18 [1,3,9,0,16,11,10,14,0,6,0,8,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step130914 : Forces 17 181 17 [1,3,9,0,16,11,10,14,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step156964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156966⟩, True.intro⟩, step156967⟩, True.intro⟩, step156968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130915 : Forces 17 181 17 [1,3,9,0,0,11,10,14,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130916 : Forces 17 181 17 [1,3,9,0,0,11,10,14,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130917 : Forces 17 181 17 [1,3,9,0,0,11,10,14,0,6,0,8,16,15,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step103845 : Forces 17 181 16 [1,3,9,0,0,11,10,14,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step130912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130913⟩, step130914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130915⟩, True.intro⟩, step130916⟩, True.intro⟩, step130917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82725 : Forces 17 181 15 [1,3,9,0,0,11,10,14,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103840⟩, step103841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103842⟩, True.intro⟩, step103843⟩, True.intro⟩, step103844⟩, step103845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103846 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step103847 : Forces 17 181 16 [1,3,9,15,0,11,10,0,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1111,p 0x85b35ac3262d44c841c314a),(555,p 0x2135ad16b588420294a)] ?_
  decide +kernel

theorem step103848 : Forces 17 181 16 [1,3,9,0,15,11,10,0,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 10007 [(277,p 0x430a0d621416a1ab499310716830a41488e41872083902),(158,p 0x430a0d61d356a18b497290714830841478c41862083102),(39,p 0x430a0d61b356a18b497290714830841468c41852082902),(317,p 0x430a0d61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step103849 : Forces 17 181 16 [1,3,9,0,0,11,10,15,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step103850 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,6,15,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103851 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,6,0,8,15,0,5,2] [] Required := by
  refine priced 9999 [(171,p 0x42839a41cc4282d4356932620e2d062a88e41872083902),(85,p 0x42839a41cc366ad431692e520e29062268a41852082902),(342,p 0x42839a41cc366ad431692a520e25062268a41852082902),(342,p 0x42839a41cc366ad431692a520e25061e68a41852082902),(171,p 0x41ce2e5ad42108162108)] ?_
  decide +kernel

theorem step103852 : Forces 17 181 16 [1,3,9,0,0,11,10,0,14,6,0,8,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step82726 : Forces 17 181 15 [1,3,9,0,0,11,10,0,14,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103847⟩, step103848⟩, True.intro⟩, True.intro⟩, step103849⟩, True.intro⟩, True.intro⟩, step103850⟩, True.intro⟩, step103851⟩, step103852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82727 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,6,14,8,0,0,5,2] [] Required := by
  refine priced 10005 [(233,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(77,p 0x86141ac20d5906a8db25a0e29062288e41872083902),(19,p 0x86141ac20d58f6a8db25a0e29062288e41872083902),(214,p 0x86141ac20d58f6a8db25a0e29062278c41862083102),(310,p 0x10b66b5855321071a48841842082102),(387,p 0x426b5a55121071a2108)] ?_
  decide +kernel

theorem step82728 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,6,0,8,14,0,5,2] [] Required := by
  refine priced 98 [(1,p 0x85073483988505a8db2620e2d062a88e41872083902),(1,p 0x85073483988505a8db25a0e29062288e41872083902),(6,p 0x85073483986cd5a8caa520e25062268a41852082902),(2,p 0x85073473986cc5a8baa4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step82729 : Forces 17 181 15 [1,3,9,0,0,11,10,0,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step67007 : Forces 17 181 14 [1,3,9,0,0,11,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step82722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82723⟩, step82724⟩, True.intro⟩, True.intro⟩, step82725⟩, step82726⟩, True.intro⟩, step82727⟩, True.intro⟩, step82728⟩, step82729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46444 : Forces 17 181 13 [1,3,9,0,0,11,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step67007
  decide +kernel

theorem step25163 : Forces 17 181 12 [1,3,9,0,0,11,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step46444
  decide +kernel

theorem step82730 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,6,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step82731 : Forces 17 181 15 [1,3,9,14,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step103853 : Forces 17 181 16 [1,3,9,0,14,0,10,11,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step103854 : Forces 17 181 16 [1,3,9,15,14,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c96940a49c99062873103186),(769,p 0x216cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step103855 : Forces 17 181 16 [1,3,9,0,14,15,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x430a0d621416a366250312714930a49489041872083902),(68,p 0x218506b0d9ab5192d2814938949878c41862083102),(473,p 0x218506b0d9ab5192d2814938949868a41852082902)] ?_
  decide +kernel

theorem step103856 : Forces 17 181 16 [1,3,9,0,14,0,10,11,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103857 : Forces 17 181 16 [1,3,9,0,14,0,10,11,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103858 : Forces 17 181 16 [1,3,9,0,14,0,10,11,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x42839a41cc4282d46cd4a0624e5ca31488e41872083902),(333,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(167,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(333,p 0x42839a41cc366ad45ca4a0524e44831458a41852082902)] ?_
  decide +kernel

theorem step103859 : Forces 17 181 16 [1,3,9,0,14,0,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 10004 [(313,p 0x2141ac366ad464b4a0524e4c831468a41852082902),(625,p 0x2141ac366ad464b4a0524e44831468a41852082902),(312,p 0xd9ad619316a2a4a503c631458841842082102),(313,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step82732 : Forces 17 181 15 [1,3,9,0,14,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103854⟩, True.intro⟩, step103855⟩, True.intro⟩, True.intro⟩, step103856⟩, True.intro⟩, step103857⟩, True.intro⟩, step103858⟩, step103859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103860 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103861 : Forces 17 181 16 [1,3,9,15,0,14,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step130918 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,6,0,8,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step130919 : Forces 17 181 17 [1,3,9,16,15,14,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step130920 : Forces 17 181 17 [1,3,9,0,15,14,10,11,16,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step130921 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,6,16,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step130922 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,6,0,8,16,0,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step130923 : Forces 17 181 17 [1,3,9,0,15,14,10,11,0,6,0,8,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step103862 : Forces 17 181 16 [1,3,9,0,15,14,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step130918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130920⟩, True.intro⟩, step130921⟩, True.intro⟩, step130922⟩, step130923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103863 : Forces 17 181 16 [1,3,9,0,0,14,10,11,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103864 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103865 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(26,p 0x42839a41cc4282d474d4a0624e31262a88e41872083902),(53,p 0x42839a41cc4282d46cc4a05a4e29262688e41872083902),(131,p 0x42839a41cc4282d46cc4a05a4e29262278e41862083102),(735,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(52,p 0x84e734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step130924 : Forces 17 181 17 [1,3,9,0,0,14,10,11,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130925 : Forces 17 181 17 [1,3,9,16,0,14,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 10000 [(341,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(682,p 0x84d6b0c98b51529281a2948),(113,p 0x84d6b0c98b51525281a2948),(682,p 0x74d6b0c96b51525281a2948),(568,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step156969 : Forces 17 181 18 [1,3,9,0,16,14,10,11,0,6,0,8,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156970 : Forces 17 181 18 [1,3,9,17,16,14,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 0 4 4 6 30 ?_
  decide +kernel

theorem step156971 : Forces 17 181 18 [1,3,9,0,16,14,10,11,17,6,0,8,0,15,5,2] [] Required := by
  refine priced 10001 [(241,p 0x10a0d61b356a18b48c5a078c41862083102),(723,p 0x10a0d61b356a18b48b5a068a41852082902),(361,p 0x6b5a64b5a82108)] ?_
  decide +kernel

theorem step172446 : Forces 17 181 19 [1,3,9,0,16,14,10,11,0,6,17,8,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172447 : Forces 17 181 19 [1,3,9,18,16,14,10,11,0,6,17,8,0,15,5,2] [] Required := by
  refine collision 0 4 9 12 31 ?_
  decide +kernel

theorem step172448 : Forces 17 181 19 [1,3,9,0,16,14,10,11,18,6,17,8,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step172449 : Forces 17 181 19 [1,3,9,0,16,14,10,11,0,6,17,8,18,15,5,2] [] Required := by
  refine collision 4 7 12 16 40 ?_
  decide +kernel

theorem step156972 : Forces 17 181 18 [1,3,9,0,16,14,10,11,0,6,17,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step172446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156973 : Forces 17 181 18 [1,3,9,0,16,14,10,11,0,6,0,8,17,15,5,2] [] Required := by
  refine collision 4 7 11 14 40 ?_
  decide +kernel

theorem step130926 : Forces 17 181 17 [1,3,9,0,16,14,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step156969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156971⟩, True.intro⟩, step156972⟩, True.intro⟩, step156973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130927 : Forces 17 181 17 [1,3,9,0,0,14,10,11,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130928 : Forces 17 181 17 [1,3,9,0,0,14,10,11,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130929 : Forces 17 181 17 [1,3,9,0,0,14,10,11,0,6,0,8,16,15,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step103866 : Forces 17 181 16 [1,3,9,0,0,14,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step130924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130925⟩, step130926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130927⟩, True.intro⟩, step130928⟩, True.intro⟩, step130929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82733 : Forces 17 181 15 [1,3,9,0,0,14,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103861⟩, step103862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103863⟩, True.intro⟩, step103864⟩, True.intro⟩, step103865⟩, step103866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82734 : Forces 17 181 15 [1,3,9,0,0,0,10,11,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82735 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,6,14,8,0,0,5,2] [] Required := by
  refine priced 9996 [(254,p 0x86141ac20d5906a8d98940c49cbaa89041872083902),(458,p 0x86141ac1ad58d6a8c96940a49c8a268a41852082902),(153,p 0x10ba6b585494a089a48841842082102),(153,p 0x10b66b5829291e5922106),(51,p 0x426b5a29291e5922106),(152,p 0x109ad68a4a47962108),(128,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step82736 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,6,0,8,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a8c96940a49c9a268a41852082902),(555,p 0x85073483986cd5a8b96940a49c8a268a41852082902),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82737 : Forces 17 181 15 [1,3,9,0,0,0,10,11,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step67008 : Forces 17 181 14 [1,3,9,0,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step82730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82731⟩, step82732⟩, step82733⟩, True.intro⟩, True.intro⟩, step82734⟩, True.intro⟩, step82735⟩, True.intro⟩, step82736⟩, step82737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46445 : Forces 17 181 13 [1,3,9,0,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step67008
  decide +kernel

theorem step25164 : Forces 17 181 12 [1,3,9,0,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step46445
  decide +kernel

theorem step25165 : Forces 17 181 12 [1,3,9,0,0,0,10,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(248,p 0x10c2835874d5a86ad264b41caa278c41862083102),(99,p 0x10c283586cd5a862d25ca41caa268a41852082902),(544,p 0x10c283586cd5a862d25ca41c99e68a41852082902),(198,p 0x10ba6b5864c5a85ad254841c79a58841842082102),(941,p 0x39ce1a294a),(544,p 0x318c)] ?_
  decide +kernel

theorem step25166 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 82 [(4,p 0x10c2835841ab20d51b64c41cba278e41872083902),(1,p 0x10c2735835ab1ad5195ca41c89e68a41852082902),(1,p 0x42d9ad6174c841c79a58841842082102),(1,p 0x109ad69544841c7962108),(3,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step25167 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 9998 [(87,p 0x10a0e69073109cb51b64b41caaa78c41862083102),(29,p 0x10a0e690730e9ab51b5ca41c9a278c41852082902),(698,p 0x10a0e690730e9ab5195ca41c9a278c41852082902),(29,p 0x10a0e690730e9ab5195ca41c99e58841842082102),(145,p 0x10a0e690730d9ab51754941c89e58841842082102),(524,p 0x318c)] ?_
  decide +kernel

theorem step25168 : Forces 17 181 12 [1,3,9,0,0,0,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step10267 : Forces 17 181 11 [1,3,9,0,0,0,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25161⟩, step25162⟩, step25163⟩, True.intro⟩, step25164⟩, step25165⟩, True.intro⟩, step25166⟩, True.intro⟩, step25167⟩, step25168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25169 : Forces 17 181 12 [1,3,9,0,0,0,0,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282eaa678c41862083102),(4,p 0x218506b109ab5192d282eaa278c41862083102),(12,p 0x218506b0e9ab5192d282a9a278c41852082902),(8,p 0x2184d6b0c98b51729282689e58841842082102),(4,p 0x2135ad325ad429292279a2108),(2,p 0x84d6b45ad625291e6962108)] ?_
  decide +kernel

theorem step25170 : Forces 17 181 12 [1,3,9,11,0,0,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c9694154d11ca40c51852882942),(769,p 0x85b35ac325ad45494a089e314a)] ?_
  decide +kernel

theorem step25171 : Forces 17 181 12 [1,3,9,0,11,0,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x10c283586cd5a8c9694154c831468c41862083102),(667,p 0x10c283586cd5a8c9694154c831468a41852082902),(1000,p 0x739c2d6b1e318c)] ?_
  decide +kernel

theorem step82738 : Forces 17 181 15 [1,3,9,0,0,11,0,10,0,6,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step82739 : Forces 17 181 15 [1,3,9,14,0,11,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step82740 : Forces 17 181 15 [1,3,9,0,14,11,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86141ac366ad464b4a0a92730839468c41852082902),(1,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step103867 : Forces 17 181 16 [1,3,9,0,0,11,14,10,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103868 : Forces 17 181 16 [1,3,9,15,0,11,14,10,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step130930 : Forces 17 181 17 [1,3,9,0,15,11,14,10,0,6,0,8,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step130931 : Forces 17 181 17 [1,3,9,16,15,11,14,10,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step130932 : Forces 17 181 17 [1,3,9,0,15,11,14,10,16,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step130933 : Forces 17 181 17 [1,3,9,0,15,11,14,10,0,6,16,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step130934 : Forces 17 181 17 [1,3,9,0,15,11,14,10,0,6,0,8,16,0,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step156974 : Forces 17 181 18 [1,3,9,0,15,11,14,10,0,6,0,8,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156975 : Forces 17 181 18 [1,3,9,17,15,11,14,10,0,6,0,8,0,16,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step156976 : Forces 17 181 18 [1,3,9,0,15,11,14,10,17,6,0,8,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156977 : Forces 17 181 18 [1,3,9,0,15,11,14,10,0,6,17,8,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156978 : Forces 17 181 18 [1,3,9,0,15,11,14,10,0,6,0,8,17,16,5,2] [] Required := by
  refine collision 4 7 12 16 40 ?_
  decide +kernel

theorem step130935 : Forces 17 181 17 [1,3,9,0,15,11,14,10,0,6,0,8,0,16,5,2] [] Required := by
  refine splitGap ?_ step156974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156976⟩, True.intro⟩, step156977⟩, True.intro⟩, step156978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103869 : Forces 17 181 16 [1,3,9,0,15,11,14,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step130930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130932⟩, True.intro⟩, step130933⟩, True.intro⟩, step130934⟩, step130935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103870 : Forces 17 181 16 [1,3,9,0,0,11,14,10,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step103871 : Forces 17 181 16 [1,3,9,0,0,11,14,10,0,6,15,8,0,0,5,2] [] Required := by
  refine priced 10006 [(463,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(93,p 0x430a0d6106ac83546cc4a05a4e29262278c41862083102),(92,p 0x42e9ad61529281a48841842082102),(46,p 0x42d9ad61529281a48841842082102),(93,p 0x42d9ad61525281a48841842082102)] ?_
  decide +kernel

theorem step103872 : Forces 17 181 16 [1,3,9,0,0,11,14,10,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(26,p 0x42839a41cc4282d474d4a0624e31262a88e41872083902),(53,p 0x42839a41cc4282d46cc4a05a4e29262688e41872083902),(131,p 0x42839a41cc4282d46cc4a05a4e29262278e41862083102),(735,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(52,p 0x84e734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step130936 : Forces 17 181 17 [1,3,9,0,0,11,14,10,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130937 : Forces 17 181 17 [1,3,9,16,0,11,14,10,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156979 : Forces 17 181 18 [1,3,9,0,16,11,14,10,0,6,0,8,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156980 : Forces 17 181 18 [1,3,9,17,16,11,14,10,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a8c96940a49c4a4c),(769,p 0xd9ad6192d6a2a4a50)] ?_
  decide +kernel

theorem step156981 : Forces 17 181 18 [1,3,9,0,16,11,14,10,17,6,0,8,0,15,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step156982 : Forces 17 181 18 [1,3,9,0,16,11,14,10,0,6,17,8,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step156983 : Forces 17 181 18 [1,3,9,0,16,11,14,10,0,6,0,8,17,15,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step130938 : Forces 17 181 17 [1,3,9,0,16,11,14,10,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step156979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156981⟩, True.intro⟩, step156982⟩, True.intro⟩, step156983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130939 : Forces 17 181 17 [1,3,9,0,0,11,14,10,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130940 : Forces 17 181 17 [1,3,9,0,0,11,14,10,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130941 : Forces 17 181 17 [1,3,9,0,0,11,14,10,0,6,0,8,16,15,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step103873 : Forces 17 181 16 [1,3,9,0,0,11,14,10,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step130936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130937⟩, step130938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130939⟩, True.intro⟩, step130940⟩, True.intro⟩, step130941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82741 : Forces 17 181 15 [1,3,9,0,0,11,14,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103868⟩, step103869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103870⟩, True.intro⟩, step103871⟩, True.intro⟩, step103872⟩, step103873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82742 : Forces 17 181 15 [1,3,9,0,0,11,0,10,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(35,p 0x86141ac4282d4356918b41728e62678c41862083102),(189,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(612,p 0x86141ac366ad4316916b41528e62268c41852082902),(248,p 0x2174d6b0c98b5111ce61a48841842082102),(165,p 0x84d6b4c96b5111ce61a2108),(294,p 0x1f35ad16b58739c294a)] ?_
  decide +kernel

theorem step82743 : Forces 17 181 15 [1,3,9,0,0,11,0,10,0,6,14,8,0,0,5,2] [] Required := by
  refine priced 9997 [(102,p 0x86141ac20d5906a8d9a94192ce62a88e41872083902),(510,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(306,p 0x2174d6b0a94941120e61a58841842082102),(102,p 0x2135ad1494911ce61a2108),(307,p 0x1ce70739c294a)] ?_
  decide +kernel

theorem step82744 : Forces 17 181 15 [1,3,9,0,0,11,0,10,0,6,0,8,14,0,5,2] [] Required := by
  refine priced 9999 [(909,p 0x85073483986cd5a8c96941524e62268c41852082902),(227,p 0x42839a64c5a8a94941120e61a48841842082102),(455,p 0x39ce16b58739c294a),(454,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step103874 : Forces 17 181 16 [1,3,9,0,0,11,0,10,0,6,0,8,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step103875 : Forces 17 181 16 [1,3,9,15,0,11,0,10,0,6,0,8,0,14,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2141ac366ad464c4a0a94731118a40c51862883142),(159,p 0x2141ac366ad45ca4a0990731118a40c51862883142),(476,p 0x426b5864c5a8a94941120e61a2948),(477,p 0x3a6b5864c5a8a9494111ce61a2948),(476,p 0x3a6b5864c5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step130942 : Forces 17 181 17 [1,3,9,0,15,11,0,10,0,6,0,8,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step130943 : Forces 17 181 17 [1,3,9,16,15,11,0,10,0,6,0,8,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step130944 : Forces 17 181 17 [1,3,9,0,15,11,16,10,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step130945 : Forces 17 181 17 [1,3,9,0,15,11,0,10,16,6,0,8,0,14,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step130946 : Forces 17 181 17 [1,3,9,0,15,11,0,10,0,6,16,8,0,14,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d6106ac735464c4a0b94730839478c41862083102),(1,p 0x10a0d60e6ac6b5464c4a0a94730839468c41862083102),(3,p 0x39ce)] ?_
  decide +kernel

theorem step130947 : Forces 17 181 17 [1,3,9,0,15,11,0,10,0,6,0,8,16,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad464b4a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step103876 : Forces 17 181 16 [1,3,9,0,15,11,0,10,0,6,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step130942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130943⟩, True.intro⟩, True.intro⟩, step130944⟩, True.intro⟩, step130945⟩, True.intro⟩, step130946⟩, True.intro⟩, step130947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130948 : Forces 17 181 17 [1,3,9,0,0,11,15,10,0,6,0,8,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130949 : Forces 17 181 17 [1,3,9,16,0,11,15,10,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156984 : Forces 17 181 18 [1,3,9,0,16,11,15,10,0,6,0,8,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156985 : Forces 17 181 18 [1,3,9,17,16,11,15,10,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step156986 : Forces 17 181 18 [1,3,9,0,16,11,15,10,17,6,0,8,0,14,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step156987 : Forces 17 181 18 [1,3,9,0,16,11,15,10,0,6,17,8,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step156988 : Forces 17 181 18 [1,3,9,0,16,11,15,10,0,6,0,8,17,14,5,2] [] Required := by
  refine collision 5 8 12 15 36 ?_
  decide +kernel

theorem step130950 : Forces 17 181 17 [1,3,9,0,16,11,15,10,0,6,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step156984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156986⟩, True.intro⟩, step156987⟩, True.intro⟩, step156988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130951 : Forces 17 181 17 [1,3,9,0,0,11,15,10,16,6,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step156989 : Forces 17 181 18 [1,3,9,0,0,11,15,10,0,6,16,8,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x2135ac2e525025271e58841842082102),(4,p 0x6b5a29291a2108),(2,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step156990 : Forces 17 181 18 [1,3,9,17,0,11,15,10,0,6,16,8,0,14,5,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step172450 : Forces 17 181 19 [1,3,9,0,17,11,15,10,0,6,16,8,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172451 : Forces 17 181 19 [1,3,9,18,17,11,15,10,0,6,16,8,0,14,5,2] [] Required := by
  refine collision 1 4 9 12 30 ?_
  decide +kernel

theorem step172452 : Forces 17 181 19 [1,3,9,0,17,11,15,10,18,6,16,8,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step172453 : Forces 17 181 19 [1,3,9,0,17,11,15,10,0,6,16,8,18,14,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step156991 : Forces 17 181 18 [1,3,9,0,17,11,15,10,0,6,16,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step172450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156992 : Forces 17 181 18 [1,3,9,0,0,11,15,10,17,6,16,8,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad162108)] ?_
  decide +kernel

theorem step156993 : Forces 17 181 18 [1,3,9,0,0,11,15,10,0,6,16,8,17,14,5,2] [] Required := by
  refine collision 5 8 12 15 36 ?_
  decide +kernel

theorem step130952 : Forces 17 181 17 [1,3,9,0,0,11,15,10,0,6,16,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step156989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156990⟩, step156991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130953 : Forces 17 181 17 [1,3,9,0,0,11,15,10,0,6,0,8,16,14,5,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad464a4a0524e25262268a41852082902),(666,p 0xc98b51529281e58841842082102),(667,p 0x325ad429291a2108)] ?_
  decide +kernel

theorem step103877 : Forces 17 181 16 [1,3,9,0,0,11,15,10,0,6,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step130948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130949⟩, step130950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130951⟩, True.intro⟩, step130952⟩, True.intro⟩, step130953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103878 : Forces 17 181 16 [1,3,9,0,0,11,0,10,15,6,0,8,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step103879 : Forces 17 181 16 [1,3,9,0,0,11,0,10,0,6,15,8,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step103880 : Forces 17 181 16 [1,3,9,0,0,11,0,10,0,6,0,8,15,14,5,2] [] Required := by
  refine priced 10003 [(732,p 0x74d5a8c96941524e62268c41852082902),(488,p 0x64c5a8a94941120e61e58841842082102),(243,p 0x64b5a8a9294111ce61a2108),(244,p 0x739c294a)] ?_
  decide +kernel

theorem step82745 : Forces 17 181 15 [1,3,9,0,0,11,0,10,0,6,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step103874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103875⟩, step103876⟩, True.intro⟩, step103877⟩, True.intro⟩, step103878⟩, True.intro⟩, step103879⟩, True.intro⟩, step103880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67009 : Forces 17 181 14 [1,3,9,0,0,11,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step82738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82739⟩, step82740⟩, True.intro⟩, step82741⟩, True.intro⟩, step82742⟩, True.intro⟩, step82743⟩, True.intro⟩, step82744⟩, step82745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46446 : Forces 17 181 13 [1,3,9,0,0,11,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step67009
  decide +kernel

theorem step25172 : Forces 17 181 12 [1,3,9,0,0,11,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step46446
  decide +kernel

theorem step82746 : Forces 17 181 15 [1,3,9,0,0,0,11,10,0,6,0,8,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step82747 : Forces 17 181 15 [1,3,9,14,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step82748 : Forces 17 181 15 [1,3,9,0,14,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86141ac366ad464b4a0524e4c831468c41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step103881 : Forces 17 181 16 [1,3,9,0,0,14,11,10,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103882 : Forces 17 181 16 [1,3,9,15,0,14,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step130954 : Forces 17 181 17 [1,3,9,0,15,14,11,10,0,6,0,8,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step130955 : Forces 17 181 17 [1,3,9,16,15,14,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step130956 : Forces 17 181 17 [1,3,9,0,15,14,11,10,16,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step130957 : Forces 17 181 17 [1,3,9,0,15,14,11,10,0,6,16,8,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x218506b0835641aa366250312716930a49488e41872083902),(1,p 0x218506b0835641aa366250312714930949488e41872083902)] ?_
  decide +kernel

theorem step130958 : Forces 17 181 17 [1,3,9,0,15,14,11,10,0,6,0,8,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(370,p 0x85073483986cd5a8b94940a49c68a41852082902)] ?_
  decide +kernel

theorem step130959 : Forces 17 181 17 [1,3,9,0,15,14,11,10,0,6,0,8,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step103883 : Forces 17 181 16 [1,3,9,0,15,14,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step130954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130956⟩, True.intro⟩, step130957⟩, True.intro⟩, step130958⟩, step130959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103884 : Forces 17 181 16 [1,3,9,0,0,14,11,10,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103885 : Forces 17 181 16 [1,3,9,0,0,14,11,10,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103886 : Forces 17 181 16 [1,3,9,0,0,14,11,10,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(26,p 0x42839a41cc4282d474d4a0624e31262a88e41872083902),(53,p 0x42839a41cc4282d46cc4a05a4e29262688e41872083902),(131,p 0x42839a41cc4282d46cc4a05a4e29262278e41862083102),(735,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(52,p 0x84e734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step130960 : Forces 17 181 17 [1,3,9,0,0,14,11,10,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130961 : Forces 17 181 17 [1,3,9,16,0,14,11,10,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156994 : Forces 17 181 18 [1,3,9,0,16,14,11,10,0,6,0,8,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156995 : Forces 17 181 18 [1,3,9,17,16,14,11,10,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 0 4 4 6 30 ?_
  decide +kernel

theorem step156996 : Forces 17 181 18 [1,3,9,0,16,14,11,10,17,6,0,8,0,15,5,2] [] Required := by
  refine priced 10001 [(241,p 0x10a0d61b356a18b48c5a078c41862083102),(723,p 0x10a0d61b356a18b48b5a068a41852082902),(361,p 0x6b5a64b5a82108)] ?_
  decide +kernel

theorem step156997 : Forces 17 181 18 [1,3,9,0,16,14,11,10,0,6,17,8,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step156998 : Forces 17 181 18 [1,3,9,0,16,14,11,10,0,6,0,8,17,15,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step130962 : Forces 17 181 17 [1,3,9,0,16,14,11,10,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step156994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156996⟩, True.intro⟩, step156997⟩, True.intro⟩, step156998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130963 : Forces 17 181 17 [1,3,9,0,0,14,11,10,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130964 : Forces 17 181 17 [1,3,9,0,0,14,11,10,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130965 : Forces 17 181 17 [1,3,9,0,0,14,11,10,0,6,0,8,16,15,5,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad464a4a0524e25262268a41852082902),(666,p 0xc98b51529281e58841842082102),(667,p 0x325ad429291a2108)] ?_
  decide +kernel

theorem step103887 : Forces 17 181 16 [1,3,9,0,0,14,11,10,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step130960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130961⟩, step130962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130963⟩, True.intro⟩, step130964⟩, True.intro⟩, step130965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82749 : Forces 17 181 15 [1,3,9,0,0,14,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103882⟩, step103883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103884⟩, True.intro⟩, step103885⟩, True.intro⟩, step103886⟩, step103887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82750 : Forces 17 181 15 [1,3,9,0,0,0,11,10,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82751 : Forces 17 181 15 [1,3,9,0,0,0,11,10,0,6,14,8,0,0,5,2] [] Required := by
  refine priced 9996 [(254,p 0x86141ac20d5906a8d98940c49cbaa89041872083902),(458,p 0x86141ac1ad58d6a8c96940a49c8a268a41852082902),(153,p 0x10ba6b585494a089a48841842082102),(153,p 0x10b66b5829291e5922106),(51,p 0x426b5a29291e5922106),(152,p 0x109ad68a4a47962108),(128,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step82752 : Forces 17 181 15 [1,3,9,0,0,0,11,10,0,6,0,8,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a8c96940a49c9a268a41852082902),(555,p 0x85073483986cd5a8b96940a49c8a268a41852082902),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82753 : Forces 17 181 15 [1,3,9,0,0,0,11,10,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step67010 : Forces 17 181 14 [1,3,9,0,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step82746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82747⟩, step82748⟩, step82749⟩, True.intro⟩, True.intro⟩, step82750⟩, True.intro⟩, step82751⟩, True.intro⟩, step82752⟩, step82753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46447 : Forces 17 181 13 [1,3,9,0,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step67010
  decide +kernel

theorem step25173 : Forces 17 181 12 [1,3,9,0,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step46447
  decide +kernel

theorem step25174 : Forces 17 181 12 [1,3,9,0,0,0,0,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(29,p 0x10c283588505a86ad235682eaa278c41862083102),(9,p 0x10c2835874d5a86ad231682aaa278c41862083102),(240,p 0x10c283586cd5a862d231682aaa278c41862083102),(29,p 0x10c283586cd5a862d231682aaa268c41862083102),(605,p 0x10c283586cd5a862d231682aaa268a41852082902),(9,p 0x10c283586cd5a862d231682a99a68a41852082902),(509,p 0x426b5a2d6b1e6962108),(29,p 0xd6b4318c)] ?_
  decide +kernel

theorem step25175 : Forces 17 181 12 [1,3,9,0,0,0,0,10,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 9999 [(91,p 0x10c2835841ab20d51b352832ba688e41872083902),(68,p 0x10c2835841ab20d51b352832ba278c41862083102),(230,p 0x10c2835841ab1ed51931282eaa278c41862083102),(31,p 0x10c2835839ab1ad51931282eaa278c41862083102),(262,p 0x10c2835835ab1ad5192d282a8a268a41852082902),(363,p 0x42d9ad61529282289a58841842082102),(637,p 0xe73879a294a)] ?_
  decide +kernel

theorem step25176 : Forces 17 181 12 [1,3,9,0,0,0,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x10a0e6907310a0b51b31282eaa278c41862083102),(314,p 0x10a0e690730e9ab5192d282aaa278c41852082902),(200,p 0x10a0e690730e9ab5192d282a9a278c41852082902),(315,p 0x10a0e690730e9ab5192d282a9a268a41852082902),(85,p 0x10a0e690730e9ab51729282a8a268a41852082902)] ?_
  decide +kernel

theorem step25177 : Forces 17 181 12 [1,3,9,0,0,0,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291e6962108)] ?_
  decide +kernel

theorem step10268 : Forces 17 181 11 [1,3,9,0,0,0,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25170⟩, step25171⟩, step25172⟩, step25173⟩, True.intro⟩, step25174⟩, True.intro⟩, step25175⟩, True.intro⟩, step25176⟩, step25177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10269 : Forces 17 181 11 [1,3,9,0,0,0,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(459,p 0x218506b0e9ab50d5a4caeaa278c41862083102),(262,p 0x218506b0d9ab50c5a4baaa9e68a41852082902),(131,p 0x218506b0d9ab50c5a4aaa89e68a41852082902),(66,p 0x10b66b5864b5a889e7962108),(426,p 0x109ad68b5ac89e6962108),(394,p 0xe73879a294a),(196,p 0x1e318c)] ?_
  decide +kernel

end Pure17L181
