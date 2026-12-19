import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25277 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step25278 : Forces 17 181 12 [1,3,10,11,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step25279 : Forces 17 181 12 [1,3,10,0,11,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(280,p 0x10c283588505a8db2620e54a31488e41872083902),(187,p 0x10c283586cc5a8cae520e44831468a41852082902),(374,p 0x10c283586cc5a8caa520e44831468a41852082902),(187,p 0x426b5a64b5a8aa2420e3c63142108),(187,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step46616 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step46617 : Forces 17 181 13 [1,3,10,12,0,11,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step46618 : Forces 17 181 13 [1,3,10,0,12,11,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10006 [(189,p 0x86141ac4282d46d9310716830a41488e41872083902),(283,p 0x86141ac366ad4655290712830841478c41862083102),(283,p 0x86141ac366ad4655290712830841468a41852082902),(566,p 0x216cd6b0c96b51544841c2108),(377,p 0x39ce264210)] ?_
  decide +kernel

theorem step103919 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103920 : Forces 17 181 16 [1,3,10,15,0,11,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step103921 : Forces 17 181 16 [1,3,10,0,15,11,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x430a0d621416a366250312714930a49489041872083902),(68,p 0x218506b0d9ab5192d2814938949878c41862083102),(473,p 0x218506b0d9ab5192d2814938949868a41852082902)] ?_
  decide +kernel

theorem step103922 : Forces 17 181 16 [1,3,10,0,0,11,9,12,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step103923 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step103924 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(26,p 0x42839a41cc4282d474d4a0624e31262a88e41872083902),(53,p 0x42839a41cc4282d46cc4a05a4e29262688e41872083902),(131,p 0x42839a41cc4282d46cc4a05a4e29262278e41862083102),(735,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(52,p 0x84e734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step103925 : Forces 17 181 16 [1,3,10,0,0,11,9,12,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step82863 : Forces 17 181 15 [1,3,10,0,0,11,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103920⟩, step103921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103922⟩, True.intro⟩, step103923⟩, True.intro⟩, step103924⟩, step103925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67204 : Forces 17 181 14 [1,3,10,0,0,11,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step82863
  decide +kernel

theorem step46619 : Forces 17 181 13 [1,3,10,0,0,11,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step67204
  decide +kernel

theorem step46620 : Forces 17 181 13 [1,3,10,0,0,11,9,0,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(235,p 0x86141ac4282d4356932620e2d062a88e41872083902),(79,p 0x86141ac366ad431692e520e29062278c41852082902),(196,p 0x86141ac366ad431692e520e29061e78c41852082902),(117,p 0x86141ac366ad431692e520e29061e68a41852082902),(157,p 0x86141ac366ad431692a520e25061e68a41852082902),(510,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step46621 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step46622 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step46623 : Forces 17 181 13 [1,3,10,0,0,11,9,0,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step25280 : Forces 17 181 12 [1,3,10,0,0,11,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46617⟩, step46618⟩, True.intro⟩, True.intro⟩, step46619⟩, step46620⟩, True.intro⟩, step46621⟩, True.intro⟩, step46622⟩, step46623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46624 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step46625 : Forces 17 181 13 [1,3,10,12,0,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step46626 : Forces 17 181 13 [1,3,10,0,12,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x86141ac4282d46cc4a0624e5ca31489041872083902),(222,p 0x86141ac366ad464b4a0524e44831468a41852082902),(445,p 0x86141ac3662d464b4a0524e44831468a41852082902),(667,p 0xe738318c)] ?_
  decide +kernel

theorem step103926 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step103927 : Forces 17 181 16 [1,3,10,15,0,12,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step103928 : Forces 17 181 16 [1,3,10,0,15,12,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x430a0d621416a366250312714930a49489041872083902),(68,p 0x218506b0d9ab5192d2814938949878c41862083102),(473,p 0x218506b0d9ab5192d2814938949868a41852082902)] ?_
  decide +kernel

theorem step103929 : Forces 17 181 16 [1,3,10,0,0,12,9,11,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103930 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103931 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10001 [(26,p 0x42839a41cc4282d474d4a0624e31262a88e41872083902),(53,p 0x42839a41cc4282d46cc4a05a4e29262688e41872083902),(131,p 0x42839a41cc4282d46cc4a05a4e29262278e41862083102),(735,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(52,p 0x84e734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step103932 : Forces 17 181 16 [1,3,10,0,0,12,9,11,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step82864 : Forces 17 181 15 [1,3,10,0,0,12,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step103926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103927⟩, step103928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103929⟩, True.intro⟩, step103930⟩, True.intro⟩, step103931⟩, step103932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67205 : Forces 17 181 14 [1,3,10,0,0,12,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step82864
  decide +kernel

theorem step46627 : Forces 17 181 13 [1,3,10,0,0,12,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step67205
  decide +kernel

theorem step46628 : Forces 17 181 13 [1,3,10,0,0,0,9,11,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x86141ac427ad435691ab40c59cbaa88e41872083902),(3,p 0x430a0d61d356a18b48b5a09a278c41852082902),(6,p 0x2184d6b0c98b50b5a489e58841842082102)] ?_
  decide +kernel

theorem step46629 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step46630 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step46631 : Forces 17 181 13 [1,3,10,0,0,0,9,11,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step25281 : Forces 17 181 12 [1,3,10,0,0,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46625⟩, step46626⟩, step46627⟩, True.intro⟩, True.intro⟩, step46628⟩, True.intro⟩, step46629⟩, True.intro⟩, step46630⟩, step46631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25282 : Forces 17 181 12 [1,3,10,0,0,0,9,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(133,p 0x10c283588505a86ad264c41cbaa88e41872083902),(200,p 0x10c283586cd5a862d25ca41caa278c41852082902),(267,p 0x10c283586cd5a862d25ca41c9a278a41852082902),(200,p 0x10c283586cd5a862d25ca41c99e68a41852082902),(67,p 0x10c283586cc5a862d254a41c89e68a41852082902),(400,p 0x84d6b4b96b5084207962108),(66,p 0x2135ad16b5884207962108)] ?_
  decide +kernel

theorem step25283 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 82 [(4,p 0x10c2835841ab20d51b64c41cba278e41872083902),(1,p 0x10c2735835ab1ad5195ca41c89e68a41852082902),(1,p 0x42d9ad6174c841c79a58841842082102),(1,p 0x109ad69544841c7962108),(3,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step25284 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0x10a0e6907310a0b51b6cd41ccaa88e41872083902),(733,p 0x10a0e690730e9ab5195ca41c9a278c41852082902),(210,p 0x10a0e690730d9ab51754941c89e58841842082102),(314,p 0x4c8420318c)] ?_
  decide +kernel

theorem step25285 : Forces 17 181 12 [1,3,10,0,0,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step10304 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25278⟩, step25279⟩, step25280⟩, True.intro⟩, step25281⟩, step25282⟩, True.intro⟩, step25283⟩, True.intro⟩, step25284⟩, step25285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25286 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa6394834618830c2),(4,p 0x218506b109ab5195cb41caa2394834618830c2),(12,p 0x218506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x2184d6b0c98b51754941c89e294824418820c2),(4,p 0x2135ad325ad455121071e314a1c318818c2),(2,p 0x2135ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25287 : Forces 17 181 12 [1,3,11,10,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step25288 : Forces 17 181 12 [1,3,0,10,11,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(159,p 0x10c2835884e5a8db2620e54931441883c718838c2),(691,p 0x10c2835874d5a8cae520e4c8314398834518828c2),(5,p 0x85b35ac3262d465729071e318a2c518828c2),(50,p 0x41ce3262d45d521071e318a24418820c2),(10,p 0x10738c98b51754841c318c24418820c2),(50,p 0x41ce16b59554841c318c24418820c2)] ?_
  decide +kernel

theorem step25289 : Forces 17 181 12 [1,3,0,10,0,11,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(194,p 0x10c283588505a8db2620e2d062641483c718838c2),(97,p 0x10c283586cd5a8cae520e290622394834518828c2),(194,p 0x10c283586cd5a8cae520e29062239482c518828c2),(292,p 0x10c283586cd5a8caa520e25061e39482c518828c2),(291,p 0x10ba6b5864c5a8aa6420e21061a294824418820c2)] ?_
  decide +kernel

theorem step25290 : Forces 17 181 12 [1,3,0,10,0,0,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x10c2835884e5a8c98940b49caa2414834618830c2),(222,p 0x10c2835874d5a8c96940a49caa2394834518828c2),(112,p 0x10c2835874d5a8c96940a49c9a2394834518828c2),(222,p 0x10c283586cd5a8c96940a49c9a239482c518828c2),(333,p 0x85d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step25291 : Forces 17 181 12 [1,3,0,10,0,0,9,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(218,p 0x10c283588505a86ad264c41cbaa41483c718838c2),(94,p 0x10c2835874d5a862d25ca41c99e39482c518828c2),(405,p 0x10c283586cc5a862d254a41c99e39482c518828c2),(249,p 0x10c26b5864c5a85ad254941c89e294824418820c2),(124,p 0x10ba6b5864c5a85ad254841c79a294824418820c2),(31,p 0xe738318c)] ?_
  decide +kernel

theorem step25292 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 9999 [(450,p 0x10c2835841ab20d51b64c41cba241483c718838c2),(241,p 0x10c2735835ab1ad5195ca41c89e31482c518828c2),(30,p 0x4309ad61754941c89e294824418820c2),(150,p 0x109ad6954c841c796294824418820c2)] ?_
  decide +kernel

theorem step25293 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 4999 [(431,p 0x10a0e690730e9ab5195ca41c9a2394834518828c2),(86,p 0x10a0e68f730d9ab51954a41c89a294824418820c2)] ?_
  decide +kernel

theorem step46632 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step46633 : Forces 17 181 13 [1,3,12,10,0,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step46634 : Forces 17 181 13 [1,3,0,10,12,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10004 [(114,p 0x4283588505a8db2620e5ca31441883c718838c2),(418,p 0x42835874d5a8cae520e4c8314398834518828c2),(343,p 0x4283586cc5a8cae520e448314398834518828c2),(76,p 0x426b5864c5a8cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step67206 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67207 : Forces 17 181 14 [1,3,13,10,0,12,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step67208 : Forces 17 181 14 [1,3,0,10,13,12,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82865 : Forces 17 181 15 [1,3,0,10,0,12,9,13,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82866 : Forces 17 181 15 [1,3,14,10,0,12,9,13,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82867 : Forces 17 181 15 [1,3,0,10,14,12,9,13,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82868 : Forces 17 181 15 [1,3,0,10,0,12,9,13,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82869 : Forces 17 181 15 [1,3,0,10,0,12,9,13,0,6,14,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step82870 : Forces 17 181 15 [1,3,0,10,0,12,9,13,0,6,0,8,14,11,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step67209 : Forces 17 181 14 [1,3,0,10,0,12,9,13,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82866⟩, True.intro⟩, step82867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82868⟩, True.intro⟩, step82869⟩, True.intro⟩, step82870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67210 : Forces 17 181 14 [1,3,0,10,0,12,9,0,13,6,0,8,0,11,5,2] [] Required := by
  refine priced 10001 [(143,p 0x2141ac4282d4356932620e2d062641483c718838c2),(571,p 0x2141ac366ad431692e520e29061e394834518828c2),(143,p 0x2141ac366ad431692e520e25061e39482c518828c2),(143,p 0xe9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step67211 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67212 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46635 : Forces 17 181 13 [1,3,0,10,0,12,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67207⟩, True.intro⟩, step67208⟩, True.intro⟩, True.intro⟩, step67209⟩, step67210⟩, True.intro⟩, step67211⟩, True.intro⟩, step67212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46636 : Forces 17 181 13 [1,3,0,10,0,0,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(121,p 0x4283588505a8d98940c49cba641483c718838c2),(61,p 0x42835874d5a8c96940a49c9a239482c518828c2),(606,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(60,p 0x426b5864c5a8b94940949c89e294824418820c2),(304,p 0x1d35ac3262d45494a089a294824418820c2)] ?_
  decide +kernel

theorem step46637 : Forces 17 181 13 [1,3,0,10,0,0,9,0,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step46638 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step46639 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25294 : Forces 17 181 12 [1,3,0,10,0,0,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step46632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46633⟩, True.intro⟩, step46634⟩, step46635⟩, True.intro⟩, step46636⟩, step46637⟩, True.intro⟩, step46638⟩, True.intro⟩, step46639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10305 : Forces 17 181 11 [1,3,0,10,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25287⟩, True.intro⟩, step25288⟩, step25289⟩, True.intro⟩, step25290⟩, step25291⟩, True.intro⟩, step25292⟩, True.intro⟩, step25293⟩, step25294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10306 : Forces 17 181 11 [1,3,0,0,10,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(256,p 0x218506b10a0b51b64c41ca9462913c718838c2),(171,p 0x218506b0d98b5195ca41c990628d2c518828c2),(428,p 0x218506b0d98b51954a41c890628d2c518828c2),(256,p 0x84d6b4c96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25295 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41c520c4cf34618830c2),(4,p 0x218506b109ab5195cb41c520c44f34618830c2),(12,p 0x218506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x2184d6b0c98b51754941c420c3cb24418820c2),(4,p 0x426b5a64b5a8aa2420e3491c318818c2),(2,p 0x426b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step46640 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step46641 : Forces 17 181 13 [1,3,11,12,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step46642 : Forces 17 181 13 [1,3,11,0,12,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10006 [(189,p 0x86141ac4282d46d9310716830a41488e41872083902),(283,p 0x86141ac366ad4655290712830841478c41862083102),(283,p 0x86141ac366ad4655290712830841468a41852082902),(566,p 0x216cd6b0c96b51544841c2108),(377,p 0x39ce264210)] ?_
  decide +kernel

theorem step67213 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67214 : Forces 17 181 14 [1,3,11,13,0,10,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67215 : Forces 17 181 14 [1,3,11,0,13,10,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(335,p 0x430a0d621416a366250312716930a49489041872083902),(48,p 0x430a0d61b356a325a50292714930949478c41852082902),(48,p 0x430a0d61b356a325a50292714930949468a41852082902),(47,p 0x218506b0d9ab5192d2814938a49868a41852082902),(288,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step67216 : Forces 17 181 14 [1,3,11,0,0,10,9,12,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67217 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step67218 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step67219 : Forces 17 181 14 [1,3,11,0,0,10,9,12,0,6,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step46643 : Forces 17 181 13 [1,3,11,0,0,10,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67214⟩, step67215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67216⟩, True.intro⟩, step67217⟩, True.intro⟩, step67218⟩, step67219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46644 : Forces 17 181 13 [1,3,11,0,0,10,9,0,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(235,p 0x86141ac4282d4356932620e2d062a88e41872083902),(79,p 0x86141ac366ad431692e520e29062278c41852082902),(196,p 0x86141ac366ad431692e520e29061e78c41852082902),(117,p 0x86141ac366ad431692e520e29061e68a41852082902),(157,p 0x86141ac366ad431692a520e25061e68a41852082902),(510,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step46645 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86141ac20d5906a8db2620e31062688e41872083902),(769,p 0x109ad6932108162108)] ?_
  decide +kernel

theorem step46646 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9996 [(33,p 0x85073483988505a8db6620e2d062a88e41872083902),(731,p 0x850734839874d5a8cae520e25062278c41852082902),(133,p 0x85073483986cd5a8caa520e25062268a41842082102),(66,p 0x85073483986cd5a8caa520e25061e58841842082102),(133,p 0x41ce325ad45512107162108)] ?_
  decide +kernel

theorem step46647 : Forces 17 181 13 [1,3,11,0,0,10,9,0,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step25296 : Forces 17 181 12 [1,3,11,0,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46641⟩, step46642⟩, True.intro⟩, True.intro⟩, step46643⟩, step46644⟩, True.intro⟩, step46645⟩, True.intro⟩, step46646⟩, step46647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46648 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e290626394834618830c2),(4,p 0x10c2835884d5a8cae5a0e290622394834618830c2),(12,p 0x10c2835874d5a8cae520e250622394834518828c2),(8,p 0x10c26b5864c5a8baa4a0e21061e294824418820c2),(4,p 0x84d6b4c96b51544841c314a1c318818c2),(2,p 0x84d6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46649 : Forces 17 181 13 [1,3,12,11,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step46650 : Forces 17 181 13 [1,3,0,11,12,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x86141ac4282d46d9310716830941442083c718838c2),(41,p 0x430a0d621396a32c96838a4184a0a34618830c2),(16,p 0x430a0d621396a32c96838a418420a34618830c2),(106,p 0x430a0d621396a32c94838a418420a34618830c2),(58,p 0x430a0d621356a32c94838a418420a34618830c2),(90,p 0x430a0d61f356a32c94838a418420a34618830c2),(16,p 0x430a0d61f356a32c94838a418420a34518828c2),(344,p 0x430a0d61b316a32a948389418420a2c518828c2),(24,p 0x218506b0d98b51954a41c4a0c2c418820c2),(115,p 0x10b66b5864b5a8aa6420e24318818c2),(24,p 0x109ad68c5acaa2420e24318818c2),(33,p 0x109ad68c5acaa2420e1c318818c2),(25,p 0x20e70c5ac9a2420e1c318818c2),(90,p 0x839c2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step46651 : Forces 17 181 13 [1,3,0,11,0,10,9,12,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(603,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x4309cd61b316a2e525025271e314824418820c2),(40,p 0x4309ad619316a2e525025271e294824418820c2),(281,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step46652 : Forces 17 181 13 [1,3,0,11,0,10,9,0,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(93,p 0x86141ac4282d4356932620e2d062641483c718838c2),(109,p 0x86141ac3a6ad43169325a0e29062239483c618830c2),(192,p 0x86141ac3a6ad431692e520e29061e394834618830c2),(156,p 0x86141ac3a6ad431692e520e29061e39482c518828c2),(300,p 0x86141ac366ad431692e520e29061e39482c518828c2),(130,p 0x42e9ad619316a16b49521071a294824418820c2)] ?_
  decide +kernel

theorem step46653 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x86141ac20d5906a8db2620e31062641483c718838c2),(445,p 0x86141ac20d58d6a8cae5a0e290622394834618830c2),(222,p 0x109ad6954c841c294a24418820c2)] ?_
  decide +kernel

theorem step46654 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 4998 [(44,p 0x85073483988505a8db25a0e290622394834618830c2),(354,p 0x850734839874d5a8cae520e250622394834518828c2),(133,p 0x42839a64c5a8baa4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step46655 : Forces 17 181 13 [1,3,0,11,0,10,9,0,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step25297 : Forces 17 181 12 [1,3,0,11,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46649⟩, True.intro⟩, step46650⟩, True.intro⟩, True.intro⟩, step46651⟩, step46652⟩, True.intro⟩, step46653⟩, True.intro⟩, step46654⟩, step46655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25298 : Forces 17 181 12 [1,3,0,0,11,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(193,p 0x10c283588505a8db2620e2d061482913c718838c2),(97,p 0x10c2835874d5a8cae520e290612828f34518828c2),(386,p 0x10c2835874d5a8cae520e250610828f34518828c2),(97,p 0x10c283586cd5a8cae520e250610828f34518828c2),(97,p 0x426b5a2d6b2a89083891c318818c2),(241,p 0x109ad68b5ac99084091c318818c2),(97,p 0x426b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step46656 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67220 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67221 : Forces 17 181 14 [1,3,12,13,0,10,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67222 : Forces 17 181 14 [1,3,12,0,13,10,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(335,p 0x430a0d621416a366250312716930a49489041872083902),(48,p 0x430a0d61b356a325a50292714930949478c41852082902),(48,p 0x430a0d61b356a325a50292714930949468a41852082902),(47,p 0x218506b0d9ab5192d2814938a49868a41852082902),(288,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step67223 : Forces 17 181 14 [1,3,12,0,0,10,9,11,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67224 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step67225 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,6,0,8,13,0,5,2] [] Required := by
  refine priced 9995 [(223,p 0x42839a41cc4282d46cd4a0624e2d262a89041872083902),(56,p 0x42839a41cc366ad464b4a0524e29262268a41852082902),(336,p 0x42839a41cc366ad45ca4a0524e25262268a41852082902),(223,p 0x2141cd20e61b356a2e525029272268a41842082102),(223,p 0x84f734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step67226 : Forces 17 181 14 [1,3,12,0,0,10,9,11,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step46657 : Forces 17 181 13 [1,3,12,0,0,10,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67221⟩, step67222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67223⟩, True.intro⟩, step67224⟩, True.intro⟩, step67225⟩, step67226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46658 : Forces 17 181 13 [1,3,0,12,0,10,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(603,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x4309cd61b316a2e525025271e314824418820c2),(40,p 0x4309ad619316a2e525025271e294824418820c2),(281,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step46659 : Forces 17 181 13 [1,3,0,0,12,10,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10007 [(383,p 0x86141ac4282d46cc4a0624e2d2614929144718838c2),(109,p 0x430a0d61b356a2e5250292714930d2c518828c2),(146,p 0x430a0d61b316a2e5250292714930d2c518828c2),(109,p 0x218506b0d98b517292812938d2c418820c2),(54,p 0x42d9ad60b5aca9294091c318818c2),(656,p 0xe73818c6)] ?_
  decide +kernel

theorem step46660 : Forces 17 181 13 [1,3,0,0,0,10,9,11,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step46661 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step46662 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step46663 : Forces 17 181 13 [1,3,0,0,0,10,9,11,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step25299 : Forces 17 181 12 [1,3,0,0,0,10,9,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46657⟩, step46658⟩, step46659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46660⟩, True.intro⟩, step46661⟩, True.intro⟩, step46662⟩, step46663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25300 : Forces 17 181 12 [1,3,0,0,0,10,9,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(203,p 0x10c283588505a872d264c41c5a0c5513c718838c2),(102,p 0x10c2835874d5a862d25ca41c520c44f34618830c2),(67,p 0x10c283586cd5a862d25ca41c520c44f2c518828c2),(373,p 0x10c283586cd5a862d25ca41c520c3cf2c518828c2),(33,p 0x10c283586cd5a862d254a41c4a0c3cf2c518828c2),(491,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step25301 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step25302 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step46664 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step46665 : Forces 17 181 13 [1,3,12,0,0,10,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step67227 : Forces 17 181 14 [1,3,0,12,0,10,9,0,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67228 : Forces 17 181 14 [1,3,13,12,0,10,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step67229 : Forces 17 181 14 [1,3,0,12,13,10,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82871 : Forces 17 181 15 [1,3,0,12,0,10,9,13,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82872 : Forces 17 181 15 [1,3,14,12,0,10,9,13,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82873 : Forces 17 181 15 [1,3,0,12,14,10,9,13,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82874 : Forces 17 181 15 [1,3,0,12,0,10,9,13,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82875 : Forces 17 181 15 [1,3,0,12,0,10,9,13,0,6,14,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step82876 : Forces 17 181 15 [1,3,0,12,0,10,9,13,0,6,0,8,14,11,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step67230 : Forces 17 181 14 [1,3,0,12,0,10,9,13,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82872⟩, True.intro⟩, step82873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82874⟩, True.intro⟩, step82875⟩, True.intro⟩, step82876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67231 : Forces 17 181 14 [1,3,0,12,0,10,9,0,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67232 : Forces 17 181 14 [1,3,0,12,0,10,9,0,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step67233 : Forces 17 181 14 [1,3,0,12,0,10,9,0,0,6,0,8,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46666 : Forces 17 181 13 [1,3,0,12,0,10,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67228⟩, True.intro⟩, step67229⟩, True.intro⟩, True.intro⟩, step67230⟩, step67231⟩, True.intro⟩, step67232⟩, True.intro⟩, step67233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46667 : Forces 17 181 13 [1,3,0,0,12,10,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9996 [(43,p 0x4283588505a8db2620e2d061482913c718838c2),(384,p 0x4283588505a8db25a0e29061482913c718838c2),(171,p 0x42835874d5a8cae520e290612828f34618830c2),(342,p 0x366b582d6b2a89083891c318818c2),(171,p 0x1ad68b5aca9084091c318818c2)] ?_
  decide +kernel

theorem step67234 : Forces 17 181 14 [1,3,0,0,0,10,9,12,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67235 : Forces 17 181 14 [1,3,13,0,0,10,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step82877 : Forces 17 181 15 [1,3,0,13,0,10,9,12,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82878 : Forces 17 181 15 [1,3,14,13,0,10,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82879 : Forces 17 181 15 [1,3,0,13,14,10,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82880 : Forces 17 181 15 [1,3,0,13,0,10,9,12,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82881 : Forces 17 181 15 [1,3,0,13,0,10,9,12,0,6,14,8,0,11,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82882 : Forces 17 181 15 [1,3,0,13,0,10,9,12,0,6,0,8,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step67236 : Forces 17 181 14 [1,3,0,13,0,10,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82878⟩, True.intro⟩, step82879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82880⟩, True.intro⟩, step82881⟩, True.intro⟩, step82882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67237 : Forces 17 181 14 [1,3,0,0,13,10,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9999 [(444,p 0x2141ac4282d46cc4a05a4e29261492913c718838c2),(223,p 0x10a0d61b316a325250292712930d2c518828c2),(444,p 0x6b5a2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step67238 : Forces 17 181 14 [1,3,0,0,0,10,9,12,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step67239 : Forces 17 181 14 [1,3,0,0,0,10,9,12,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step67240 : Forces 17 181 14 [1,3,0,0,0,10,9,12,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step46668 : Forces 17 181 13 [1,3,0,0,0,10,9,12,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67235⟩, step67236⟩, step67237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67238⟩, True.intro⟩, step67239⟩, True.intro⟩, step67240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46669 : Forces 17 181 13 [1,3,0,0,0,10,9,0,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step46670 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step46671 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step25303 : Forces 17 181 12 [1,3,0,0,0,10,9,0,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step46664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46665⟩, step46666⟩, step46667⟩, True.intro⟩, True.intro⟩, step46668⟩, step46669⟩, True.intro⟩, step46670⟩, True.intro⟩, step46671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10307 : Forces 17 181 11 [1,3,0,0,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25296⟩, step25297⟩, step25298⟩, True.intro⟩, True.intro⟩, step25299⟩, step25300⟩, True.intro⟩, step25301⟩, True.intro⟩, step25302⟩, step25303⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
