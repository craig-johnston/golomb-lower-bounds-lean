import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33205 : Forces 17 181 13 [1,3,7,0,0,0,9,0,0,5,12,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xeb663184c84206962108)] ?_
  decide +kernel

theorem step57708 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,0,12,0,0,6,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step57709 : Forces 17 181 14 [1,3,7,13,0,0,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step74297 : Forces 17 181 15 [1,3,7,0,13,0,9,0,0,5,0,12,0,0,6,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step74298 : Forces 17 181 15 [1,3,7,14,13,0,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step93673 : Forces 17 181 16 [1,3,7,0,13,14,9,0,0,5,0,12,0,0,6,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step93674 : Forces 17 181 16 [1,3,7,15,13,14,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32c96838a4184a0a),(4,p 0x430a0d621356a32b96838a418420a),(12,p 0x430a0d61d356a32b948389418420a),(8,p 0x2184d6b0c98b51754941c420c),(4,p 0x426b5a64b5a8aa2420e),(2,p 0x426b5a2d6b264210)] ?_
  decide +kernel

theorem step93675 : Forces 17 181 16 [1,3,7,0,13,14,9,15,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 10002 [(179,p 0x430a0d621416a366250312716930a49488e41872083902),(535,p 0x218506b0d9ab5192d2814938949878c41862083102),(1429,p 0xe9ad68b5ac4a52),(178,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step93676 : Forces 17 181 16 [1,3,7,0,13,14,9,0,15,5,0,12,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x430a0d621416a1ab499310716830a41488e41872083902),(1,p 0x430a0d6213d6a1ab4992d0714830a41478e41872083902),(4,p 0x430a0d61b356a18b497290712830841468c41852082902)] ?_
  decide +kernel

theorem step93677 : Forces 17 181 16 [1,3,7,0,13,14,9,0,0,5,15,12,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step93678 : Forces 17 181 16 [1,3,7,0,13,14,9,0,0,5,0,12,15,0,6,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step93679 : Forces 17 181 16 [1,3,7,0,13,14,9,0,0,5,0,12,0,15,6,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step74299 : Forces 17 181 15 [1,3,7,0,13,14,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step93673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93675⟩, step93676⟩, True.intro⟩, step93677⟩, True.intro⟩, step93678⟩, step93679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74300 : Forces 17 181 15 [1,3,7,0,13,0,9,14,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x86141ac366ad464b4a0524e4c831478c41862083102),(3,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(4,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step74301 : Forces 17 181 15 [1,3,7,0,13,0,9,0,14,5,0,12,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x86139ac3662d431692a520e44731468a41852082902),(2,p 0x1d35ad16b588420318c)] ?_
  decide +kernel

theorem step74302 : Forces 17 181 15 [1,3,7,0,13,0,9,0,0,5,14,12,0,0,6,2] [] Required := by
  refine priced 10004 [(385,p 0x86141ac20d5906a8db2620e54931488e41872083902),(384,p 0x4309cd60d6acbaa520e44731458a41852082902),(385,p 0x2135ad2a89083873182108),(384,p 0x3a6b5a4c8420318c)] ?_
  decide +kernel

theorem step74303 : Forces 17 181 15 [1,3,7,0,13,0,9,0,0,5,0,12,14,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a8caa520e4c831468a41852082902)] ?_
  decide +kernel

theorem step74304 : Forces 17 181 15 [1,3,7,0,13,0,9,0,0,5,0,12,0,14,6,2] [] Required := by
  refine priced 9999 [(278,p 0x42835874d5a8cae520e4c831478c41862083102),(555,p 0x4283586cd5a8caa520e44831468a41852082902),(1389,p 0x1ad6972d6a2a89083873182108)] ?_
  decide +kernel

theorem step57710 : Forces 17 181 14 [1,3,7,0,13,0,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step74297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74298⟩, True.intro⟩, step74299⟩, True.intro⟩, step74300⟩, step74301⟩, True.intro⟩, step74302⟩, True.intro⟩, step74303⟩, step74304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74305 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,0,12,0,0,6,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step74306 : Forces 17 181 15 [1,3,7,14,0,13,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step93680 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,0,12,0,0,6,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step93681 : Forces 17 181 16 [1,3,7,15,14,13,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step93682 : Forces 17 181 16 [1,3,7,0,14,13,9,15,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 10007 [(233,p 0x430a0d621416a366250312716930a49488e41872083902),(465,p 0x218506b0e9ab5192d2814938a49878c41862083102),(697,p 0xe9ad68b5ac4a52),(233,p 0x3a6b5a)] ?_
  decide +kernel

theorem step93683 : Forces 17 181 16 [1,3,7,0,14,13,9,0,15,5,0,12,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x430a0d621416a1ab499310716830a41488e41872083902),(1,p 0x430a0d6213d6a1ab4992d0714830a41478e41872083902),(4,p 0x430a0d61b356a18b497290712830841468c41852082902)] ?_
  decide +kernel

theorem step93684 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,15,12,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step93685 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,0,12,15,0,6,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step118209 : Forces 17 181 17 [1,3,7,0,14,13,9,0,0,5,0,12,0,15,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step118210 : Forces 17 181 17 [1,3,7,16,14,13,9,0,0,5,0,12,0,15,6,2] [] Required := by
  refine collision 2 4 13 16 23 ?_
  decide +kernel

theorem step149170 : Forces 17 181 18 [1,3,7,0,14,13,9,16,0,5,0,12,0,15,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step149171 : Forces 17 181 18 [1,3,7,17,14,13,9,16,0,5,0,12,0,15,6,2] [] Required := by
  refine collision 2 5 5 8 38 ?_
  decide +kernel

theorem step149172 : Forces 17 181 18 [1,3,7,0,14,13,9,16,17,5,0,12,0,15,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step149173 : Forces 17 181 18 [1,3,7,0,14,13,9,16,0,5,17,12,0,15,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step149174 : Forces 17 181 18 [1,3,7,0,14,13,9,16,0,5,0,12,17,15,6,2] [] Required := by
  refine collision 5 8 12 15 38 ?_
  decide +kernel

theorem step118211 : Forces 17 181 17 [1,3,7,0,14,13,9,16,0,5,0,12,0,15,6,2] [] Required := by
  refine splitGap ?_ step149170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149172⟩, True.intro⟩, step149173⟩, True.intro⟩, step149174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118212 : Forces 17 181 17 [1,3,7,0,14,13,9,0,16,5,0,12,0,15,6,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step118213 : Forces 17 181 17 [1,3,7,0,14,13,9,0,0,5,16,12,0,15,6,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step118214 : Forces 17 181 17 [1,3,7,0,14,13,9,0,0,5,0,12,16,15,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4655290710830841468a41852082902),(1,p 0x2d6b264210)] ?_
  decide +kernel

theorem step93686 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,0,12,0,15,6,2] [] Required := by
  refine splitGap ?_ step118209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118211⟩, step118212⟩, True.intro⟩, step118213⟩, True.intro⟩, step118214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74307 : Forces 17 181 15 [1,3,7,0,14,13,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step93680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93682⟩, step93683⟩, True.intro⟩, step93684⟩, True.intro⟩, step93685⟩, step93686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93687 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,0,12,0,0,6,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step93688 : Forces 17 181 16 [1,3,7,15,0,13,9,14,0,5,0,12,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step118215 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,0,12,0,0,6,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step118216 : Forces 17 181 17 [1,3,7,16,15,13,9,14,0,5,0,12,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step118217 : Forces 17 181 17 [1,3,7,0,15,13,9,14,16,5,0,12,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x86141ac3a6ad4316918b40b59c78c41862083102),(625,p 0x430a0d61b356a18b48b5a068a41852082902),(312,p 0x426b5a5cb5a82108)] ?_
  decide +kernel

theorem step118218 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,16,12,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step118219 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,0,12,16,0,6,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step118220 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,0,12,0,16,6,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step93689 : Forces 17 181 16 [1,3,7,0,15,13,9,14,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step118215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118217⟩, True.intro⟩, step118218⟩, True.intro⟩, step118219⟩, step118220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93690 : Forces 17 181 16 [1,3,7,0,0,13,9,14,15,5,0,12,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x10c283586cd5a862d22d682268c41852082902),(278,p 0x86135ac3262d42d691e58841842082102),(278,p 0x109ad6992d6a1a2108)] ?_
  decide +kernel

theorem step93691 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,15,12,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(124,p 0x430a0d60d6ac6b5464b4a0524e25262268a41852082902),(617,p 0x42e9ad61525281a48841842082102),(124,p 0x426b5a2929162108),(493,p 0x74d6b4294a)] ?_
  decide +kernel

theorem step118221 : Forces 17 181 17 [1,3,7,0,0,13,9,14,0,5,0,12,15,0,6,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step118222 : Forces 17 181 17 [1,3,7,16,0,13,9,14,0,5,0,12,15,0,6,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step118223 : Forces 17 181 17 [1,3,7,0,16,13,9,14,0,5,0,12,15,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(645,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(967,p 0xe7385ad6)] ?_
  decide +kernel

theorem step118224 : Forces 17 181 17 [1,3,7,0,0,13,9,14,16,5,0,12,15,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x85073483986cd5a862d22d682268c41852082902),(1,p 0x2141cd3262d42d691e58841842082102),(1,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step149175 : Forces 17 181 18 [1,3,7,0,0,13,9,14,0,5,16,12,15,0,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step149176 : Forces 17 181 18 [1,3,7,17,0,13,9,14,0,5,16,12,15,0,6,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step149177 : Forces 17 181 18 [1,3,7,0,17,13,9,14,0,5,16,12,15,0,6,2] [] Required := by
  refine priced 5000 [(213,p 0x10a0e690730839641ca366250312716930a49488e41872083902),(106,p 0x42839a41cc1ce5992d2814938a49878c41862083102)] ?_
  decide +kernel

theorem step149178 : Forces 17 181 18 [1,3,7,0,0,13,9,14,17,5,16,12,15,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step149179 : Forces 17 181 18 [1,3,7,0,0,13,9,14,0,5,16,12,15,17,6,2] [] Required := by
  refine collision 6 8 13 15 23 ?_
  decide +kernel

theorem step118225 : Forces 17 181 17 [1,3,7,0,0,13,9,14,0,5,16,12,15,0,6,2] [] Required := by
  refine splitGap ?_ step149175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149176⟩, step149177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118226 : Forces 17 181 17 [1,3,7,0,0,13,9,14,0,5,0,12,15,16,6,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step93692 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,0,12,15,0,6,2] [] Required := by
  refine splitGap ?_ step118221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118222⟩, step118223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118224⟩, True.intro⟩, step118225⟩, True.intro⟩, True.intro⟩, step118226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93693 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,0,12,0,15,6,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step74308 : Forces 17 181 15 [1,3,7,0,0,13,9,14,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step93687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93688⟩, step93689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93690⟩, True.intro⟩, step93691⟩, True.intro⟩, step93692⟩, step93693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74309 : Forces 17 181 15 [1,3,7,0,0,13,9,0,14,5,0,12,0,0,6,2] [] Required := by
  refine priced 9999 [(98,p 0x86141ac4282d4356932620e2d062a88e41872083902),(98,p 0x86141ac366ad431692e520e29062278c41862083102),(392,p 0x86141ac366ad431692e520e25062268c41852082902),(98,p 0x86141ac366ad431692e520e25062268a41852082902),(196,p 0x86141ac366ad431692e520e25061e68a41852082902),(491,p 0x2135ad2e5ad42108162108)] ?_
  decide +kernel

theorem step74310 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,14,12,0,0,6,2] [] Required := by
  refine priced 10008 [(455,p 0x86141ac20d5906a8db2620e2d062a88e41872083902),(151,p 0x2174d6b0baa420e21061a48841842082102),(303,p 0x10ba6b5855121071a48841842082102),(455,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step74311 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,0,12,14,0,6,2] [] Required := by
  refine priced 9998 [(147,p 0x85073483988505a8db25a0e29062678e41872083902),(441,p 0x85073483986cd5a8cae520e25062268a41852082902),(294,p 0x85073483986cd5a8caa520e21062268a41852082902),(74,p 0x85073483986cd5a8caa520e21061e68a41852082902),(73,p 0x85073473986cc5a8baa4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step74312 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,0,12,0,14,6,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step57711 : Forces 17 181 14 [1,3,7,0,0,13,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step74305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74306⟩, step74307⟩, True.intro⟩, True.intro⟩, step74308⟩, step74309⟩, True.intro⟩, step74310⟩, True.intro⟩, step74311⟩, step74312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74313 : Forces 17 181 15 [1,3,7,0,0,0,9,13,0,5,0,12,0,0,6,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step74314 : Forces 17 181 15 [1,3,7,14,0,0,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step74315 : Forces 17 181 15 [1,3,7,0,14,0,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x86141ac366ad464b4a0524e4c831478c41862083102),(3,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(4,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step93694 : Forces 17 181 16 [1,3,7,0,0,14,9,13,0,5,0,12,0,0,6,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step93695 : Forces 17 181 16 [1,3,7,15,0,14,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step118227 : Forces 17 181 17 [1,3,7,0,15,14,9,13,0,5,0,12,0,0,6,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step118228 : Forces 17 181 17 [1,3,7,16,15,14,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step118229 : Forces 17 181 17 [1,3,7,0,15,14,9,13,16,5,0,12,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step118230 : Forces 17 181 17 [1,3,7,0,15,14,9,13,0,5,16,12,0,0,6,2] [] Required := by
  refine priced 51 [(2,p 0x218506b0835641aa366250312716930a49488e41872083902),(1,p 0x218506b0835641aa3662502d2714930949488e41872083902)] ?_
  decide +kernel

theorem step118231 : Forces 17 181 17 [1,3,7,0,15,14,9,13,0,5,0,12,16,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(645,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(967,p 0xe7385ad6)] ?_
  decide +kernel

theorem step118232 : Forces 17 181 17 [1,3,7,0,15,14,9,13,0,5,0,12,0,16,6,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step93696 : Forces 17 181 16 [1,3,7,0,15,14,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step118227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118229⟩, True.intro⟩, step118230⟩, True.intro⟩, step118231⟩, step118232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93697 : Forces 17 181 16 [1,3,7,0,0,14,9,13,15,5,0,12,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x10c283586cd5a862d22d682268c41852082902),(278,p 0x86135ac3262d42d691e58841842082102),(278,p 0x109ad6992d6a1a2108)] ?_
  decide +kernel

theorem step93698 : Forces 17 181 16 [1,3,7,0,0,14,9,13,0,5,15,12,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(124,p 0x430a0d60d6ac6b5464b4a0524e25262268a41852082902),(617,p 0x42e9ad61525281a48841842082102),(124,p 0x426b5a2929162108),(493,p 0x74d6b4294a)] ?_
  decide +kernel

theorem step93699 : Forces 17 181 16 [1,3,7,0,0,14,9,13,0,5,0,12,15,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x42839a41cc366ad464b4a0524e25262268a41852082902),(370,p 0x2141cd20e61b356a2e525029272268a41852082902)] ?_
  decide +kernel

theorem step93700 : Forces 17 181 16 [1,3,7,0,0,14,9,13,0,5,0,12,0,15,6,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step74316 : Forces 17 181 15 [1,3,7,0,0,14,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step93694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93695⟩, step93696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93697⟩, True.intro⟩, step93698⟩, True.intro⟩, step93699⟩, step93700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74317 : Forces 17 181 15 [1,3,7,0,0,0,9,13,14,5,0,12,0,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0x86141ac366ad4316916b40b59caa278c41852082902),(371,p 0x2184d6b0d98b50b5a489e58a41842082102),(740,p 0x2184d6b0c98b50b5a489e58841842082102),(371,p 0x6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step74318 : Forces 17 181 15 [1,3,7,0,0,0,9,13,0,5,14,12,0,0,6,2] [] Required := by
  refine priced 9996 [(248,p 0x86141ac20d5906a8d98940c49cba689041872083902),(63,p 0x86141ac1ad58d6a8c96940a49c9a268a41852082902),(434,p 0x86141ac1ad58d6a8c96940a49c8a268a41852082902),(125,p 0x10ba6b585494a089a58841842082102),(434,p 0x109ad68a4a47962108)] ?_
  decide +kernel

theorem step74319 : Forces 17 181 15 [1,3,7,0,0,0,9,13,0,5,0,12,14,0,6,2] [] Required := by
  refine priced 10001 [(769,p 0x85073483986cd5a8c96940a49c9a268a41852082902),(385,p 0x85073473986cd5a8b94940949c89e58a41852082902),(384,p 0x739c2d6b1a294a)] ?_
  decide +kernel

theorem step74320 : Forces 17 181 15 [1,3,7,0,0,0,9,13,0,5,0,12,0,14,6,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step57712 : Forces 17 181 14 [1,3,7,0,0,0,9,13,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step74313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74314⟩, step74315⟩, step74316⟩, True.intro⟩, True.intro⟩, step74317⟩, True.intro⟩, step74318⟩, True.intro⟩, step74319⟩, step74320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57713 : Forces 17 181 14 [1,3,7,0,0,0,9,0,13,5,0,12,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x10c273586cc5a862d254a41c89e58a41852082902),(1,p 0x74d6b45ad621081a294a)] ?_
  decide +kernel

theorem step57714 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,13,12,0,0,6,2] [] Required := by
  refine priced 10003 [(367,p 0x10c2835841ab20d51b64c41caa688e41872083902),(92,p 0x10c2835835ab1ad5195ca41c9a268a41852082902),(183,p 0x86139ac1ad59954a41c89e58a41852082902),(46,p 0x86139ac1ad59754941c89e58a41852082902),(138,p 0x86135ac1ad59754941c89e58841842082102),(229,p 0x109ad69544841c7962108),(184,p 0x109ad69344841c7962108)] ?_
  decide +kernel

theorem step57715 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,0,12,13,0,6,2] [] Required := by
  refine priced 10000 [(119,p 0x10a0e6907310a0b51b64b41caa278e41872083902),(536,p 0x10a0e690730d9ab5195ca41c9a268a41852082902),(357,p 0x10a0e690730d9ab51954a41c89e68a41852082902),(59,p 0x10738c96b51544841c79a2108)] ?_
  decide +kernel

theorem step57716 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,0,12,0,13,6,2] [] Required := by
  refine priced 10002 [(270,p 0x8506b0d9ab51954a41c8a268a41852082902),(271,p 0x8506b0d98b51954a41c8a268a41852082902),(270,p 0x8506b0d98b51954941c89e68a41852082902),(270,p 0x74d6b0c96b51544841c79a48841842082102),(1622,p 0xd6b4b96b51544841c7962108)] ?_
  decide +kernel

theorem step33206 : Forces 17 181 13 [1,3,7,0,0,0,9,0,0,5,0,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step57708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57709⟩, step57710⟩, step57711⟩, True.intro⟩, step57712⟩, step57713⟩, True.intro⟩, step57714⟩, True.intro⟩, step57715⟩, step57716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57717 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,0,0,12,0,6,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51964b41caa678c41862083102),(4,p 0x2141cd4309ab5195cb41caa278c41862083102),(12,p 0x2141cd42e9ab5195ca41c9a278c41852082902),(8,p 0x2141cd36c98b51754941c89e58841842082102),(4,p 0x41ce32c96b51544841c79a2108),(2,p 0x41ce325ad64c84206962108)] ?_
  decide +kernel

theorem step57718 : Forces 17 181 14 [1,3,7,13,0,0,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine priced 10002 [(85,p 0x10a0e6a18505a8db25a0e5d51ca40e51872883942),(129,p 0x10a0e6a184e5a8db25a0e5511ca40e51862883142),(42,p 0x10a0e6a174d5a8cae520e4d11ca40c51862883142),(428,p 0x10a0e6a16cd5a8cae520e4d118a40c51852882942),(256,p 0x42839a6d9316a2ea9083913c52902946),(43,p 0x84e734db262d4555210722314a),(299,p 0x10738cae5ad455121071e294a),(171,p 0xe738631821081a294a)] ?_
  decide +kernel

theorem step57719 : Forces 17 181 14 [1,3,7,0,13,0,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e69d6cd5a8baa520e44731468a41852082902),(2,p 0x39ce325ad64c8420318c)] ?_
  decide +kernel

theorem step74321 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,0,0,12,0,6,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step74322 : Forces 17 181 15 [1,3,7,14,0,13,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine priced 10002 [(85,p 0x8507350c282d46d92d071683151ca40e51872883942),(129,p 0x8507350c272d46d92d071483111ca40e51862883142),(42,p 0x8507350ba6ad465729071283111ca40c51862883142),(428,p 0x8507350b66ad4657290712831118a40c51852882942),(256,p 0x2141cd36c98b51754841c420c3c52902946),(43,p 0x42739a6d9316a2aa908388418314a),(299,p 0x41ce32b96b51544841c294a),(171,p 0x39ce18c608420294a)] ?_
  decide +kernel

theorem step93701 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,0,0,12,0,6,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d0714830941478c41862083102),(4,p 0x8507350c26ad46572d0714830841478c41862083102),(12,p 0x8507350ba6ad4657290712830841478c41852082902),(8,p 0x42839a6d9316a2ea92838841858841842082102),(4,p 0x41ce32c96b51544841c2108),(2,p 0x41ce325ad64c84202108)] ?_
  decide +kernel

theorem step93702 : Forces 17 181 16 [1,3,7,15,14,13,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step118233 : Forces 17 181 17 [1,3,7,0,14,13,9,15,0,5,0,0,12,0,6,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a3262502d2714930949478c41862083102),(4,p 0x2141cd4309ab5192d2816938a49878c41862083102),(12,p 0x2141cd42e9ab5192d2814938949878c41852082902),(8,p 0x10a0e69b64c5a8b94940949c58841842082102),(4,p 0x41ce32c96b50a4a42108),(2,p 0x10738c96b5894a42108)] ?_
  decide +kernel

theorem step118234 : Forces 17 181 17 [1,3,7,16,14,13,9,15,0,5,0,0,12,0,6,2] [] Required := by
  refine collision 2 5 5 8 37 ?_
  decide +kernel

theorem step118235 : Forces 17 181 17 [1,3,7,0,14,13,9,15,16,5,0,0,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step149180 : Forces 17 181 18 [1,3,7,0,14,13,9,15,0,5,16,0,12,0,6,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step149181 : Forces 17 181 18 [1,3,7,17,14,13,9,15,0,5,16,0,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step149182 : Forces 17 181 18 [1,3,7,0,14,13,9,15,17,5,16,0,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step149183 : Forces 17 181 18 [1,3,7,0,14,13,9,15,0,5,16,17,12,0,6,2] [] Required := by
  refine priced 5000 [(213,p 0x10a0e690730839641ca366250312716930a49488e41872083902),(106,p 0x42839a41cc1ce5992d2814938a49878c41862083102)] ?_
  decide +kernel

theorem step149184 : Forces 17 181 18 [1,3,7,0,14,13,9,15,0,5,16,0,12,17,6,2] [] Required := by
  refine collision 5 8 12 16 37 ?_
  decide +kernel

theorem step118236 : Forces 17 181 17 [1,3,7,0,14,13,9,15,0,5,16,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step149180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149182⟩, True.intro⟩, True.intro⟩, step149183⟩, True.intro⟩, step149184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118237 : Forces 17 181 17 [1,3,7,0,14,13,9,15,0,5,0,16,12,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(645,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(967,p 0xe7385ad6)] ?_
  decide +kernel

theorem step118238 : Forces 17 181 17 [1,3,7,0,14,13,9,15,0,5,0,0,12,16,6,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step93703 : Forces 17 181 16 [1,3,7,0,14,13,9,15,0,5,0,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step118233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118235⟩, True.intro⟩, step118236⟩, step118237⟩, True.intro⟩, step118238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93704 : Forces 17 181 16 [1,3,7,0,14,13,9,0,15,5,0,0,12,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x42839a85b356a18b497290714830841478c41862083102),(715,p 0x3dce32b96b5084202108),(1428,p 0x739c64b5ac4210),(714,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step93705 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,15,0,12,0,6,2] [] Required := by
  refine priced 9997 [(309,p 0x42839a85062c83146d92d0716830a41488e41872083902),(103,p 0x42839a85062c83146d92d0714830941478e41872083902),(619,p 0x2141cd366316318a2ea90838841858841842082102),(103,p 0x739c318c264210)] ?_
  decide +kernel

theorem step93706 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,0,15,12,0,6,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step93707 : Forces 17 181 16 [1,3,7,0,14,13,9,0,0,5,0,0,12,15,6,2] [] Required := by
  refine collision 4 6 12 14 27 ?_
  decide +kernel

theorem step74323 : Forces 17 181 15 [1,3,7,0,14,13,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step93701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93703⟩, step93704⟩, True.intro⟩, step93705⟩, step93706⟩, True.intro⟩, step93707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93708 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,0,0,12,0,6,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step93709 : Forces 17 181 16 [1,3,7,15,0,13,9,14,0,5,0,0,12,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step118239 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,0,0,12,0,6,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a3262502d2714930949478c41862083102),(4,p 0x2141cd4309ab5192d2816938a49878c41862083102),(12,p 0x2141cd42e9ab5192d2814938949878c41852082902),(8,p 0x10a0e69b64c5a8b94940949c58841842082102),(4,p 0x41ce32c96b50a4a42108),(2,p 0x10738c96b5894a42108)] ?_
  decide +kernel

theorem step118240 : Forces 17 181 17 [1,3,7,16,15,13,9,14,0,5,0,0,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step118241 : Forces 17 181 17 [1,3,7,0,15,13,9,14,16,5,0,0,12,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x42839a85d356a18b48b5a078c41852082902),(1,p 0x2141cd36c98b50b5a458841842082102)] ?_
  decide +kernel

theorem step149185 : Forces 17 181 18 [1,3,7,0,15,13,9,14,0,5,16,0,12,0,6,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step149186 : Forces 17 181 18 [1,3,7,17,15,13,9,14,0,5,16,0,12,0,6,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step149187 : Forces 17 181 18 [1,3,7,0,15,13,9,14,17,5,16,0,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step170144 : Forces 17 181 19 [1,3,7,0,15,13,9,14,0,5,16,17,12,0,6,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step170145 : Forces 17 181 19 [1,3,7,18,15,13,9,14,0,5,16,17,12,0,6,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step170146 : Forces 17 181 19 [1,3,7,0,15,13,9,14,18,5,16,17,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step170147 : Forces 17 181 19 [1,3,7,0,15,13,9,14,0,5,16,17,12,18,6,2] [] Required := by
  refine collision 9 12 12 16 38 ?_
  decide +kernel

theorem step149188 : Forces 17 181 18 [1,3,7,0,15,13,9,14,0,5,16,17,12,0,6,2] [] Required := by
  refine splitGap ?_ step170144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149189 : Forces 17 181 18 [1,3,7,0,15,13,9,14,0,5,16,0,12,17,6,2] [] Required := by
  refine collision 6 8 13 15 23 ?_
  decide +kernel

theorem step118242 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,16,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step149185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149187⟩, True.intro⟩, True.intro⟩, step149188⟩, True.intro⟩, step149189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118243 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,0,16,12,0,6,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step118244 : Forces 17 181 17 [1,3,7,0,15,13,9,14,0,5,0,0,12,16,6,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step93710 : Forces 17 181 16 [1,3,7,0,15,13,9,14,0,5,0,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step118239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118241⟩, True.intro⟩, step118242⟩, step118243⟩, True.intro⟩, step118244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93711 : Forces 17 181 16 [1,3,7,0,0,13,9,14,15,5,0,0,12,0,6,2] [] Required := by
  refine priced 10002 [(85,p 0x42839a861416a1ab48c5a05ace2d662a78e41872083902),(129,p 0x2141cd4309cb50d5a462d02d672278e41862083102),(42,p 0x10a0e6a174d5a862d22d682278c41862083102),(428,p 0x10a0e6a16cd5a862d22d682268c41852082902),(256,p 0x850734db262d42d691e58a41842082102),(43,p 0x42739a6d9316a1a48841842082102),(299,p 0x839c6572d6a162108),(171,p 0x1ce70c630294a)] ?_
  decide +kernel

theorem step118245 : Forces 17 181 17 [1,3,7,0,0,13,9,14,0,5,15,0,12,0,6,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step118246 : Forces 17 181 17 [1,3,7,16,0,13,9,14,0,5,15,0,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step149190 : Forces 17 181 18 [1,3,7,0,16,13,9,14,0,5,15,0,12,0,6,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step149191 : Forces 17 181 18 [1,3,7,17,16,13,9,14,0,5,15,0,12,0,6,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step149192 : Forces 17 181 18 [1,3,7,0,16,13,9,14,17,5,15,0,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step149193 : Forces 17 181 18 [1,3,7,0,16,13,9,14,0,5,15,17,12,0,6,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step149194 : Forces 17 181 18 [1,3,7,0,16,13,9,14,0,5,15,0,12,17,6,2] [] Required := by
  refine collision 6 8 13 15 23 ?_
  decide +kernel

theorem step118247 : Forces 17 181 17 [1,3,7,0,16,13,9,14,0,5,15,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step149190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149192⟩, True.intro⟩, True.intro⟩, step149193⟩, True.intro⟩, step149194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118248 : Forces 17 181 17 [1,3,7,0,0,13,9,14,16,5,15,0,12,0,6,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step118249 : Forces 17 181 17 [1,3,7,0,0,13,9,14,0,5,15,16,12,0,6,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step118250 : Forces 17 181 17 [1,3,7,0,0,13,9,14,0,5,15,0,12,16,6,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step93712 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,15,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step118245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118246⟩, step118247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118248⟩, True.intro⟩, True.intro⟩, step118249⟩, True.intro⟩, step118250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93713 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,0,15,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x42839a41cc366ad464b4a0524e25262268a41852082902),(370,p 0x2141cd20e61b356a2e525029272268a41852082902)] ?_
  decide +kernel

theorem step93714 : Forces 17 181 16 [1,3,7,0,0,13,9,14,0,5,0,0,12,15,6,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step74324 : Forces 17 181 15 [1,3,7,0,0,13,9,14,0,5,0,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step93708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93709⟩, step93710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93711⟩, True.intro⟩, step93712⟩, step93713⟩, True.intro⟩, step93714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74325 : Forces 17 181 15 [1,3,7,0,0,13,9,0,14,5,0,0,12,0,6,2] [] Required := by
  refine priced 10000 [(286,p 0x8507350b66ad431692e520e29062278c41862083102),(571,p 0x8507350b66ad431692e520e25062268a41852082902),(1143,p 0xf738cae5ad42108162108)] ?_
  decide +kernel

theorem step74326 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,14,0,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x8507350a0c590628db25a0e2d062a88e41872083902),(1,p 0x850734e9ac58c628baa4a0e21061e58a41842082102),(1,p 0x850734d98c58c628baa420e21061e58841842082102)] ?_
  decide +kernel

theorem step74327 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,0,14,12,0,6,2] [] Required := by
  refine priced 9998 [(147,p 0x85073483988505a8db25a0e29062678e41872083902),(441,p 0x85073483986cd5a8cae520e25062268a41852082902),(294,p 0x85073483986cd5a8caa520e21062268a41852082902),(74,p 0x85073483986cd5a8caa520e21061e68a41852082902),(73,p 0x85073473986cc5a8baa4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step74328 : Forces 17 181 15 [1,3,7,0,0,13,9,0,0,5,0,0,12,14,6,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step57720 : Forces 17 181 14 [1,3,7,0,0,13,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step74321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74322⟩, step74323⟩, True.intro⟩, True.intro⟩, step74324⟩, step74325⟩, True.intro⟩, step74326⟩, step74327⟩, True.intro⟩, step74328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57721 : Forces 17 181 14 [1,3,7,0,0,0,9,13,0,5,0,0,12,0,6,2] [] Required := by
  refine priced 10001 [(417,p 0x10a0e6a16cd5a8c96940a49c9a268a41852082902),(208,p 0x10a0e6a16cd5a8b96940a49c8a268a41852082902),(417,p 0x10a0e69d6cd5a8b94940a49c89e58a41852082902),(208,p 0x10a0e69b64c5a8b94940949c89e58841842082102),(208,p 0x1ce7192d6b1a294a),(417,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step57722 : Forces 17 181 14 [1,3,7,0,0,0,9,0,13,5,0,0,12,0,6,2] [] Required := by
  refine priced 10003 [(421,p 0x10a0e6a16cd5a862d25ca41c9a268c41852082902),(211,p 0x10a0e6a16cd5a862d254a41c89e68a41852082902),(421,p 0x10a0e69d6cc5a85ad254a41c89e58a41852082902),(105,p 0x10a0e69b64c5a85ad254941c89e58841842082102),(737,p 0xe738cae5ad421081a294a)] ?_
  decide +kernel

theorem step57723 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,13,0,12,0,6,2] [] Required := by
  refine priced 10004 [(286,p 0x10a0e6a1418b20c51b64b41caa688e41872083902),(857,p 0x10a0e69b358b18c51754941c89e58a41842082102),(571,p 0x39ce18c61321081a294a)] ?_
  decide +kernel

theorem step57724 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,0,13,12,0,6,2] [] Required := by
  refine priced 10000 [(119,p 0x10a0e6907310a0b51b64b41caa278e41872083902),(536,p 0x10a0e690730d9ab5195ca41c9a268a41852082902),(357,p 0x10a0e690730d9ab51954a41c89e68a41852082902),(59,p 0x10738c96b51544841c79a2108)] ?_
  decide +kernel

theorem step57725 : Forces 17 181 14 [1,3,7,0,0,0,9,0,0,5,0,0,12,13,6,2] [] Required := by
  refine priced 10000 [(123,p 0x42d9ab51954a41c89e58a41852082902),(988,p 0x3ac98b51754941c89e58841842082102),(124,p 0x3ac98b51754841c79e58841842082102),(493,p 0x36c96b51544841c79a58841842082102),(741,p 0x36b96b51544841c79a2108),(247,p 0x32b96b5084206962108)] ?_
  decide +kernel

theorem step33207 : Forces 17 181 13 [1,3,7,0,0,0,9,0,0,5,0,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step57717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57718⟩, step57719⟩, step57720⟩, True.intro⟩, step57721⟩, step57722⟩, True.intro⟩, step57723⟩, step57724⟩, True.intro⟩, step57725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33208 : Forces 17 181 13 [1,3,7,0,0,0,9,0,0,5,0,0,0,12,6,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad64c84206962108)] ?_
  decide +kernel

theorem step2675 : Forces 17 181 10 [1,3,7,0,0,0,0,9,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x430c2e9ab51931282eaa278c41862083102),(4,p 0x430c2d9ab5192d282a9a268c41852082902),(1,p 0x430b6c98b51729282689e58841842082102),(2,p 0x430b6c98b51729282289e58841842082102),(1,p 0x42eb6c98b51529282289a58841842082102),(1,p 0x1d6d95cb5a879a294a),(3,p 0x75b64b5ac79a294a),(1,p 0x739c64b5ac79a294a)] ?_
  decide +kernel

theorem step2676 : Forces 17 181 10 [1,3,7,0,0,0,0,0,9,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(273,p 0x430c2f9ab50d5a4caeaa278c41862083102),(228,p 0x430c2e9ab50d5a4baeaa278c41862083102),(137,p 0x430bad9ab50c5a4baa89e68a41852082902),(45,p 0x430b6c98b50b5a4aa689e58a41842082102),(274,p 0x430b6c98b50b5a4aa689e58841842082102),(45,p 0x42eb6c98b50b5a4aa679e58841842082102),(46,p 0x85b64b5ac99e6962108),(342,p 0x85b64b5ac89e6962108),(45,p 0x75b318c2279a294a),(456,p 0x1d6cc63079a294a)] ?_
  decide +kernel

theorem step2677 : Forces 17 181 10 [1,3,7,0,0,0,0,0,0,5,9,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x75b318c2689e6962108)] ?_
  decide +kernel

theorem step2678 : Forces 17 181 10 [1,3,7,0,0,0,0,0,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(97,p 0x430a0d621416a36caeaa678e41872083902),(583,p 0x430a0d61b356a32baa9a268c41852082902),(170,p 0x430a0d61b356a32baa89e68a41852082902),(267,p 0x42e9ad619316a2a9a279a48841842082102),(24,p 0x109ad6992d6a2a89e79a2108),(340,p 0x1ce70b5ac9a279a294a),(242,p 0x39ce2279a294a),(49,p 0xe73889e318c),(534,p 0x1e318c),(48,p 0x318c)] ?_
  decide +kernel

theorem step2679 : Forces 17 181 10 [1,3,7,0,0,0,0,0,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(278,p 0x42839a85d356a32baaaa278c41862083102),(278,p 0x42839a85b356a32baa9a268a41852082902),(277,p 0x42839a85b356a2ebaa89e68a41852082902),(278,p 0x42839a6d9316a2eaa289e58841842082102),(556,p 0x1ce7195cb5a89a279a294a),(555,p 0x1e318c)] ?_
  decide +kernel

theorem step2680 : Forces 17 181 10 [1,3,7,0,0,0,0,0,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b2689e6962108)] ?_
  decide +kernel

theorem step1072 : Forces 17 181 8 [1,3,0,7,0,0,0,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(47,p 0x861861416a36cb2ba641483c718838c2),(155,p 0x8618613d6a32caeaa241483c718838c2),(62,p 0x861861396a32caeaa2414834618830c2),(68,p 0x86185d356a32baaaa2394834618830c2),(135,p 0x86185b356a32baa9a239482c518828c2),(181,p 0x86185b356a32baa99e39482c518828c2),(36,p 0x86185b316a32baa89e39482c518828c2),(342,p 0x8616d9316a2eaa689a314824418820c2),(32,p 0x85d659316a2a9a279a294824418820c2),(290,p 0x739c)] ?_
  decide +kernel

end Pure17L181
