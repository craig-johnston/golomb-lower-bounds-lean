import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30974 : Forces 17 181 12 [1,6,0,0,0,0,10,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931281693954cf34618830c2),(4,p 0x218506b109ab5192d2816939544f34618830c2),(12,p 0x218506b0e9ab5192d2814939344f34518828c2),(8,p 0x2184d6b0c98b51729281293913cb24418820c2),(4,p 0x109ad6992d6a14948f3491c318818c2),(2,p 0x426b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step56381 : Forces 17 181 13 [1,6,11,0,0,0,10,9,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step56382 : Forces 17 181 13 [1,6,11,12,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(715,p 0x85d35ac3262d454a4a089a2948)] ?_
  decide +kernel

theorem step56383 : Forces 17 181 13 [1,6,11,0,12,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 200 [(3,p 0x86141ac4282d46cc4a0624e5ca31489041872083902),(1,p 0x86141ac4282d464c4a05a4e54a31489041872083902),(4,p 0x86141ac366ad464b4a0524e54831478c41852082902),(9,p 0x86141ac366ad464b4a0524e44831468a41852082902),(3,p 0x109ad6972d6a1494863182108),(7,p 0xf738318c)] ?_
  decide +kernel

theorem step56384 : Forces 17 181 13 [1,6,11,0,0,12,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(270,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(271,p 0x86141ac366ad464b4a0524e29262268a41852082902),(540,p 0x2184d6b0c98b51529281e58841842082102)] ?_
  decide +kernel

theorem step56385 : Forces 17 181 13 [1,6,11,0,0,0,10,9,12,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(85,p 0x86141ac4282d4356918b40b59cbaa78e41872083902),(129,p 0x86141ac4272d4356918b40b59caa278e41862083102),(42,p 0x430a0d61d356a18b48b5a09a278c41862083102),(428,p 0x430a0d61b356a18b48b5a09a268c41852082902),(256,p 0x2184d6b0c98b50b5a489e58a41842082102),(43,p 0x10ba6b5864c5a889a48841842082102),(299,p 0x426b5a5cb5a87962108),(171,p 0x1d35ad1a294a)] ?_
  decide +kernel

theorem step56386 : Forces 17 181 13 [1,6,11,0,0,0,10,9,0,4,12,8,0,0,3,2] [] Required := by
  refine priced 9997 [(228,p 0x86141ac20d5906a8d9a940c49cca689041872083902),(228,p 0x86141ac20d5906a8d98940c49cba288e41862083102),(152,p 0x8613dac1ad58d6a8c96940a49c89e68a41842082102),(647,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step56387 : Forces 17 181 13 [1,6,11,0,0,0,10,9,0,4,0,8,12,0,3,2] [] Required := by
  refine priced 49 [(4,p 0x850734839874d5a8c96940a49c9a278c41852082902),(1,p 0x85073483986cd5a8c96940a49c89e58841842082102)] ?_
  decide +kernel

theorem step56388 : Forces 17 181 13 [1,6,11,0,0,0,10,9,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step30975 : Forces 17 181 12 [1,6,11,0,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56382⟩, step56383⟩, step56384⟩, True.intro⟩, True.intro⟩, step56385⟩, True.intro⟩, step56386⟩, True.intro⟩, step56387⟩, step56388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30976 : Forces 17 181 12 [1,6,0,11,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(159,p 0x10c283588505a8c98940b49caa241483c618830c2),(317,p 0x10c2835874d5a8c96940a49caa2394834518828c2),(318,p 0x10c283586cd5a8c96940a49c9a239482c518828c2),(53,p 0x86135ac3262d454a4a089a294824418820c2),(264,p 0x85b35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step30977 : Forces 17 181 12 [1,6,0,0,11,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(141,p 0x10c283588505a8d98940c49cb9462913c718838c2),(36,p 0x10c283588505a8d98940c49ca9462913c618830c2),(141,p 0x10c2835874d5a8c96940a49ca90628f34518828c2),(353,p 0x10c2835874d5a8c96940a49c990628f34518828c2),(142,p 0x10c283586cd5a8c96940a49c990628d2c518828c2),(70,p 0x10b66b5864c5a8a94940949c88e628b24418820c2),(778,p 0xe73818c6)] ?_
  decide +kernel

theorem step30978 : Forces 17 181 12 [1,6,0,0,0,11,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 4999 [(169,p 0x10c283588505a8d98940c49c5a4c55144718838c2),(19,p 0x10c283586cd5a8c96940a49c524c44d2c418820c2),(19,p 0x10c2835864c5a8b94940a49c4a4c44d2c418820c2),(94,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(150,p 0x86135ac3262d454a4a04a4e3cb24418820c2),(94,p 0x4309ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step30979 : Forces 17 181 12 [1,6,0,0,0,0,10,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 1000000 [(2445,p 0x10c283588505a882d2316816b3975533c718838c2),(6866,p 0x10c2835884d5a86ad2316816b3954cf3c618830c2),(37410,p 0x10c2835884d5a862d2316816b3954cf34618830c2),(447,p 0x86141ac3e62d4316916b4154cf34518828c2),(94,p 0x86141ac3a62d4316916b4154cf34518828c2),(447,p 0x86141ac3a62d4316916b41344f34518828c2),(2469,p 0x86141ac3662d4316916b4133cf34518828c2),(446,p 0x86141ac3662d4316916b4133cf2c518828c2),(17518,p 0x86141ac3662d4316916b4133cd2c518828c2),(2915,p 0x430a0d61b316a18b4933cd2c518828c2),(518,p 0x430a0d619316a16b4933cd24418820c2),(5478,p 0x4309ad619316a16b4913cb24418820c2),(20363,p 0x4309ad6192d6a16b48f3cb24418820c2),(14837,p 0x2135ad16b58f2c91c318818c2)] ?_
  decide +kernel

theorem step30980 : Forces 17 181 12 [1,6,0,0,0,0,10,9,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step30981 : Forces 17 181 12 [1,6,0,0,0,0,10,9,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step56389 : Forces 17 181 13 [1,6,0,0,0,0,10,9,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step56390 : Forces 17 181 13 [1,6,12,0,0,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step56391 : Forces 17 181 13 [1,6,0,12,0,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(74,p 0x4283588505a8c98940b49caa241483c618830c2),(74,p 0x4283588505a8c98940b49caa2414834618830c2),(74,p 0x42835884f5a8c98940b49caa2414834618830c2),(259,p 0x4283586cd5a8c96940a49caa2394834518828c2),(260,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(37,p 0x4283586cc5a8c96940a49c8a239482c518828c2),(333,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step56392 : Forces 17 181 13 [1,6,0,0,12,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 9997 [(98,p 0x4283588505a8c98940c49ca94629144718838c2),(196,p 0x4283588505a8c98940c49ca9462913c618830c2),(588,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(589,p 0x631818c6)] ?_
  decide +kernel

theorem step56393 : Forces 17 181 13 [1,6,0,0,0,12,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(263,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(53,p 0x4283588505a8c98940b49c524c4513c618830c2),(263,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(210,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(158,p 0x109ad619316a2a525034b24418820c2)] ?_
  decide +kernel

theorem step56394 : Forces 17 181 13 [1,6,0,0,0,0,10,9,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 8 10 13 16 16 ?_
  decide +kernel

theorem step56395 : Forces 17 181 13 [1,6,0,0,0,0,10,9,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

theorem step56396 : Forces 17 181 13 [1,6,0,0,0,0,10,9,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step30982 : Forces 17 181 12 [1,6,0,0,0,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step56389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56390⟩, step56391⟩, step56392⟩, step56393⟩, True.intro⟩, True.intro⟩, step56394⟩, True.intro⟩, step56395⟩, True.intro⟩, step56396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13609 : Forces 17 181 11 [1,6,0,0,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step30974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30975⟩, step30976⟩, step30977⟩, step30978⟩, True.intro⟩, True.intro⟩, step30979⟩, True.intro⟩, step30980⟩, True.intro⟩, step30981⟩, step30982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13610 : Forces 17 181 11 [1,6,0,0,0,0,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a462d05553cd34518828c2)] ?_
  decide +kernel

theorem step13611 : Forces 17 181 11 [1,6,0,0,0,0,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 10001 [(169,p 0x218506b0835641aa3262506574d144618830c2),(42,p 0x218506b0835641aa32625065745144618830c2),(43,p 0x218506b0835635aa32625065544f34618830c2),(169,p 0x218506b0835635aa3262505d544f34618830c2),(84,p 0x218506b0835635aa325a505d544f34618830c2),(43,p 0x218506b0835635aa325a505d344f34518828c2),(127,p 0x218506b0735635aa325a5055344f34518828c2),(42,p 0x218506b0735635aa325a5055344d2c518828c2),(169,p 0x2135ad2a4a5044d2c924318818c2),(190,p 0x84d6b44a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step13612 : Forces 17 181 11 [1,6,0,0,0,0,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 10001 [(42,p 0x2141cd20e621416a366a5065755134618830c2),(21,p 0x2141cd20e621416a366a505d544f34518828c2),(734,p 0x2141cd20e61d356a325a5055344f34518828c2),(21,p 0x2141cd20e61d356a325a5055344d2c518828c2),(167,p 0x2141cd20e61b356a2e525055344b24418820c2)] ?_
  decide +kernel

theorem step30983 : Forces 17 181 12 [1,6,0,0,0,0,0,9,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step56397 : Forces 17 181 13 [1,6,11,0,0,0,0,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa678c41862083102),(4,p 0x8506b109ab5192d282eaa278c41862083102),(12,p 0x8506b0e9ab5192d282a9a278c41852082902),(8,p 0x84d6b0c98b51729282689e58841842082102),(4,p 0x35ad325ad429292279a2108),(2,p 0xd6b45ad625291e6962108)] ?_
  decide +kernel

theorem step56398 : Forces 17 181 13 [1,6,11,12,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 5001 [(435,p 0x4283586cc5a8b94941544f18a40a51852882942),(217,p 0x74d6b0c98b51729282279a2948),(435,p 0xd6b4c96b50a4a489e314a)] ?_
  decide +kernel

theorem step56399 : Forces 17 181 13 [1,6,11,0,12,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(189,p 0x4283588505a8d98941954a31488e41862083102),(754,p 0x4283586cc5a8c96941544831468a41852082902),(378,p 0x5ad63c63182108),(377,p 0x1e318c)] ?_
  decide +kernel

theorem step92934 : Forces 17 181 15 [1,6,11,0,0,12,0,9,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92935 : Forces 17 181 15 [1,6,11,14,0,12,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac366ad464b4a0a90731118a40c51852882942),(2,p 0x426b5864c5a8a94941120e61a2948),(3,p 0x2d6b12948739c294a),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step92936 : Forces 17 181 15 [1,6,11,0,14,12,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac366ad464b4a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step148622 : Forces 17 181 17 [1,6,11,0,0,12,14,9,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148623 : Forces 17 181 17 [1,6,11,16,0,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281a2948),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step177618 : Forces 17 181 20 [1,6,11,0,16,12,14,9,0,4,0,8,0,10,3,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177619 : Forces 17 181 20 [1,6,11,19,16,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 5 8 35 ?_
  decide +kernel

theorem step177620 : Forces 17 181 20 [1,6,11,0,16,12,14,9,19,4,0,8,0,10,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step177621 : Forces 17 181 20 [1,6,11,0,16,12,14,9,0,4,19,8,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step177622 : Forces 17 181 20 [1,6,11,0,16,12,14,9,0,4,0,8,19,10,3,2] [] Required := by
  refine collision 4 7 11 16 42 ?_
  decide +kernel

theorem step176552 : Forces 17 181 19 [1,6,11,0,16,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step177618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177620⟩, True.intro⟩, step177621⟩, True.intro⟩, step177622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169879 : Forces 17 181 18 [1,6,11,0,16,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 0 3 ?_ step176552
  decide +kernel

theorem step148624 : Forces 17 181 17 [1,6,11,0,16,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 1 3 ?_ step169879
  decide +kernel

theorem step148625 : Forces 17 181 17 [1,6,11,0,0,12,14,9,16,4,0,8,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d431691e68a41842082102),(1,p 0x1ad6972d6a1a2108),(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step148626 : Forces 17 181 17 [1,6,11,0,0,12,14,9,0,4,16,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step148627 : Forces 17 181 17 [1,6,11,0,0,12,14,9,0,4,0,8,16,10,3,2] [] Required := by
  refine collision 5 7 12 14 26 ?_
  decide +kernel

theorem step117457 : Forces 17 181 16 [1,6,11,0,0,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step148622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148623⟩, step148624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148625⟩, True.intro⟩, step148626⟩, True.intro⟩, step148627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92937 : Forces 17 181 15 [1,6,11,0,0,12,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117457
  decide +kernel

theorem step92938 : Forces 17 181 15 [1,6,11,0,0,12,0,9,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step92939 : Forces 17 181 15 [1,6,11,0,0,12,0,9,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step92940 : Forces 17 181 15 [1,6,11,0,0,12,0,9,0,4,0,8,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73531 : Forces 17 181 14 [1,6,11,0,0,12,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step92934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92935⟩, step92936⟩, True.intro⟩, step92937⟩, True.intro⟩, step92938⟩, True.intro⟩, step92939⟩, True.intro⟩, step92940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56400 : Forces 17 181 13 [1,6,11,0,0,12,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73531
  decide +kernel

theorem step56401 : Forces 17 181 13 [1,6,11,0,0,0,12,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(417,p 0x4283586cd5a8c96940a49c8a268a41852082902),(833,p 0x42735864c5a8a94940949c89e58841842082102),(833,p 0xd6b4b96b5094a46962108),(1250,p 0x16b5894a46962108),(834,p 0x1a294a)] ?_
  decide +kernel

theorem step56402 : Forces 17 181 13 [1,6,11,0,0,0,0,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1e6962108)] ?_
  decide +kernel

theorem step56403 : Forces 17 181 13 [1,6,11,0,0,0,0,9,0,4,12,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a25291e6962108)] ?_
  decide +kernel

theorem step56404 : Forces 17 181 13 [1,6,11,0,0,0,0,9,0,4,0,8,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa678c41862083102),(4,p 0x109ab5192d282eaa278c41862083102),(12,p 0xe9ab5192d282a9a278c41852082902),(8,p 0xc98b51729282689e58841842082102),(4,p 0x325ad429292279a2108),(2,p 0x5ad625291e6962108)] ?_
  decide +kernel

theorem step30984 : Forces 17 181 12 [1,6,11,0,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56398⟩, step56399⟩, step56400⟩, step56401⟩, True.intro⟩, step56402⟩, True.intro⟩, step56403⟩, True.intro⟩, step56404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30985 : Forces 17 181 12 [1,6,0,11,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(333,p 0x8506b109cb51931282eaa2414834618830c2),(167,p 0x8506b0d9ab51931282aaa2394834518828c2),(333,p 0x8506b0d98b5192d282a8a231482c518828c2),(167,p 0x7cd6b0c98b51529282289a294824418820c2),(333,p 0x3c631818c6),(167,p 0x1e318c)] ?_
  decide +kernel

theorem step30986 : Forces 17 181 12 [1,6,0,0,11,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10005 [(145,p 0x8506b10a0b519312832a9462913c618830c2),(145,p 0x8506b109eb51931282ea92629134618830c2),(145,p 0x8506b0e9ab51931282aa90628f34618830c2),(435,p 0x8506b0d98b5192d282a890628d2c518828c2),(434,p 0x3c631818c6)] ?_
  decide +kernel

theorem step56405 : Forces 17 181 13 [1,6,0,0,0,11,0,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step92941 : Forces 17 181 15 [1,6,12,0,0,11,0,9,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92942 : Forces 17 181 15 [1,6,12,14,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac366ad464b4a0a90731118a40c51852882942),(2,p 0x426b5864c5a8a94941120e61a2948),(3,p 0x2d6b12948739c294a),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step92943 : Forces 17 181 15 [1,6,12,0,14,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 99 [(3,p 0x2141ac4282d464c4a0b94730a39488e41862083102),(1,p 0x2141ac3a6ad464c4a0a94730839478c41862083102),(1,p 0x2141ac366ad464c4a0a94730839478c41852082902),(3,p 0x2141ac366ad464b4a0a92730839468c41852082902),(2,p 0x39ce)] ?_
  decide +kernel

theorem step148628 : Forces 17 181 17 [1,6,12,0,0,11,14,9,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148629 : Forces 17 181 17 [1,6,12,16,0,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step169880 : Forces 17 181 18 [1,6,12,0,16,11,14,9,0,4,0,8,0,10,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177928 : Forces 17 181 21 [1,6,12,17,16,11,14,9,0,4,0,8,0,10,3,2] [20] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step177929 : Forces 17 181 21 [1,6,12,17,16,11,14,9,20,4,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 7 10 33 ?_
  decide +kernel

theorem step177977 : Forces 17 181 22 [1,6,12,17,16,11,14,9,0,4,20,8,0,10,3,2] [21] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a),(4,p 0x2141ac20d58d6a8c96940b49c524c),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c),(8,p 0x426b585ca4a04a4e),(4,p 0xd6b45252),(2,p 0xd6b44a52)] ?_
  decide +kernel

theorem step177978 : Forces 17 181 22 [1,6,12,17,16,11,14,9,21,4,20,8,0,10,3,2] [] Required := by
  refine collision 2 5 8 11 45 ?_
  decide +kernel

theorem step177979 : Forces 17 181 22 [1,6,12,17,16,11,14,9,0,4,20,8,21,10,3,2] [] Required := by
  refine collision 0 4 12 16 36 ?_
  decide +kernel

theorem step177930 : Forces 17 181 21 [1,6,12,17,16,11,14,9,0,4,20,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step177977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177931 : Forces 17 181 21 [1,6,12,17,16,11,14,9,0,4,0,8,20,10,3,2] [] Required := by
  refine collision 1 4 12 16 35 ?_
  decide +kernel

theorem step177623 : Forces 17 181 20 [1,6,12,17,16,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step177928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177929⟩, True.intro⟩, step177930⟩, True.intro⟩, step177931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176553 : Forces 17 181 19 [1,6,12,17,16,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 0 3 ?_ step177623
  decide +kernel

theorem step169881 : Forces 17 181 18 [1,6,12,17,16,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 1 3 ?_ step176553
  decide +kernel

theorem step169882 : Forces 17 181 18 [1,6,12,0,16,11,14,9,17,4,0,8,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61b356a18b48b5a068c41852082902),(1,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step169883 : Forces 17 181 18 [1,6,12,0,16,11,14,9,0,4,17,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step169884 : Forces 17 181 18 [1,6,12,0,16,11,14,9,0,4,0,8,17,10,3,2] [] Required := by
  refine collision 4 6 12 14 27 ?_
  decide +kernel

theorem step148630 : Forces 17 181 17 [1,6,12,0,16,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step169880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169882⟩, True.intro⟩, step169883⟩, True.intro⟩, step169884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148631 : Forces 17 181 17 [1,6,12,0,0,11,14,9,16,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step148632 : Forces 17 181 17 [1,6,12,0,0,11,14,9,0,4,16,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step148633 : Forces 17 181 17 [1,6,12,0,0,11,14,9,0,4,0,8,16,10,3,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step117458 : Forces 17 181 16 [1,6,12,0,0,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step148628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148629⟩, step148630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148631⟩, True.intro⟩, step148632⟩, True.intro⟩, step148633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92944 : Forces 17 181 15 [1,6,12,0,0,11,14,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117458
  decide +kernel

theorem step92945 : Forces 17 181 15 [1,6,12,0,0,11,0,9,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step92946 : Forces 17 181 15 [1,6,12,0,0,11,0,9,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step92947 : Forces 17 181 15 [1,6,12,0,0,11,0,9,0,4,0,8,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73532 : Forces 17 181 14 [1,6,12,0,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step92941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92942⟩, step92943⟩, True.intro⟩, step92944⟩, True.intro⟩, step92945⟩, True.intro⟩, step92946⟩, True.intro⟩, step92947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56406 : Forces 17 181 13 [1,6,12,0,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73532
  decide +kernel

theorem step56407 : Forces 17 181 13 [1,6,0,12,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(189,p 0x4283588505a8c98941728e62241483c618830c2),(188,p 0x42835874d5a8c98941528e622394834618830c2),(189,p 0x42835874d5a8c98941528e622394834518828c2),(189,p 0x4283586cd5a8c96941528e622394834518828c2),(188,p 0x426b5864c5a8b94941120e61a294824418820c2),(378,p 0x739c18c6)] ?_
  decide +kernel

theorem step56408 : Forces 17 181 13 [1,6,0,0,12,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56409 : Forces 17 181 13 [1,6,0,0,0,11,12,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(155,p 0x4283588505a8c98940c49c5a4c5513c618830c2),(155,p 0x4283588505a8c98940b49c524c4d13c618830c2),(310,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(78,p 0x4283586cd5a8c96940a49c524c44f2c518828c2),(232,p 0x109ad619316a2a525034b24418820c2),(775,p 0x18c6)] ?_
  decide +kernel

theorem step56410 : Forces 17 181 13 [1,6,0,0,0,11,0,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(411,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52,p 0x42835874d5a862d231682a51cc44f34618830c2),(51,p 0x4283586cd5a862d231682a51cc44f34618830c2),(52,p 0x4283586cd5a862d22d682a49cc44f34518828c2),(308,p 0x42835864c5a862d22d682a49cc3cd2c418820c2),(51,p 0x2139ac3262d42d692641cc34d24418820c2),(283,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step56411 : Forces 17 181 13 [1,6,0,0,0,11,0,9,0,4,12,8,0,10,3,2] [] Required := by
  refine priced 10007 [(541,p 0x42835841ab20d51b31282e59cc45134618830c2),(540,p 0x1ad69525282239cc34924318818c2),(270,p 0x1ad6894a439ce2c91c318818c2),(541,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step56412 : Forces 17 181 13 [1,6,0,0,0,11,0,9,0,4,0,8,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30987 : Forces 17 181 12 [1,6,0,0,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56406⟩, step56407⟩, step56408⟩, True.intro⟩, step56409⟩, True.intro⟩, step56410⟩, True.intro⟩, step56411⟩, True.intro⟩, step56412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56413 : Forces 17 181 13 [1,6,0,0,0,0,11,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step56414 : Forces 17 181 13 [1,6,12,0,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x4283586cd5a8c96940a49c9a268a41852082902),(1,p 0xb5ac6962108),(1,p 0x318c)] ?_
  decide +kernel

theorem step56415 : Forces 17 181 13 [1,6,0,12,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(74,p 0x4283588505a8c98940b49caa241483c618830c2),(74,p 0x4283588505a8c98940b49caa2414834618830c2),(74,p 0x42835884f5a8c98940b49caa2414834618830c2),(259,p 0x4283586cd5a8c96940a49caa2394834518828c2),(260,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(37,p 0x4283586cc5a8c96940a49c8a239482c518828c2),(333,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step56416 : Forces 17 181 13 [1,6,0,0,12,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9997 [(98,p 0x4283588505a8c98940c49ca94629144718838c2),(196,p 0x4283588505a8c98940c49ca9462913c618830c2),(588,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(589,p 0x631818c6)] ?_
  decide +kernel

theorem step56417 : Forces 17 181 13 [1,6,0,0,0,12,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 99 [(1,p 0x4283588505a8d98940c49c5a4c55144718838c2),(2,p 0x4283588505a8c98940b49c524c45134618830c2),(5,p 0x4283586cd5a8c96940a49c524c44f2c518828c2),(1,p 0x59218c6),(2,p 0x1218c6),(11,p 0x18c6)] ?_
  decide +kernel

theorem step56418 : Forces 17 181 13 [1,6,0,0,0,0,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 999999 [(7092,p 0x4283588505a86ad2316818b39755144718838c2),(5656,p 0x4283588505a862d2316816b3955513c618830c2),(11581,p 0x42835874e5a862d2316816b39544f34618830c2),(90,p 0x2141ac3a6ad4316916b41544f34618830c2),(30344,p 0x2141ac3a6ad4316916b41344f34518828c2),(89,p 0x2141ac366ad4316916b41344d34518828c2),(10414,p 0x2141ac366ad4316916b41144d34518828c2),(6015,p 0x10a0d619316a16b4913cb24418820c2),(30254,p 0x109ad619316a16b4913cb24418820c2),(7900,p 0xd6b4b96b50f3491c318818c2),(2873,p 0xd6b4b96b50d3491c318818c2),(4848,p 0xb96b50d2c91c318818c2)] ?_
  decide +kernel

theorem step56419 : Forces 17 181 13 [1,6,0,0,0,0,11,9,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step56420 : Forces 17 181 13 [1,6,0,0,0,0,11,9,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step30988 : Forces 17 181 12 [1,6,0,0,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56414⟩, step56415⟩, step56416⟩, step56417⟩, True.intro⟩, True.intro⟩, step56418⟩, True.intro⟩, step56419⟩, True.intro⟩, step56420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30989 : Forces 17 181 12 [1,6,0,0,0,0,0,9,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step30990 : Forces 17 181 12 [1,6,0,0,0,0,0,9,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step30991 : Forces 17 181 12 [1,6,0,0,0,0,0,9,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step13613 : Forces 17 181 11 [1,6,0,0,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step30983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30984⟩, step30985⟩, step30986⟩, step30987⟩, step30988⟩, True.intro⟩, step30989⟩, True.intro⟩, step30990⟩, True.intro⟩, step30991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4761 : Forces 17 181 10 [1,6,0,0,0,0,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(151,p 0x430a0d621416a1cb4996575513c718838c2),(252,p 0x430a0d61d356a18b49955544f34518828c2),(75,p 0x430a0d61d356a18b49755344f34518828c2),(252,p 0x430a0d61b356a18b4975533cf34518828c2),(75,p 0x430a0d619316a18b4975533cd2c418820c2),(25,p 0x4309ed619316a18b4955513cd2c418820c2),(25,p 0x2135ad16b5913cf3491c318818c2),(340,p 0x2135ad16b5913cd2c91c318818c2),(25,p 0x2135ad2279a294a1c318818c2)] ?_
  decide +kernel

theorem step4762 : Forces 17 181 10 [1,6,0,0,0,0,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine priced 10004 [(71,p 0x430a0d6106ac83546db6594d13c718838c2),(177,p 0x430a0d6106ac83546db6594513c718838c2),(106,p 0x430a0d6106ac83546db6574513c618830c2),(71,p 0x430a0d6106ac6b546595d544f34618830c2),(177,p 0x430a0d60e6ac6b5465755344f34518828c2),(71,p 0x10b66b585d54512cb24418820c2),(619,p 0x426b5a4d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step4763 : Forces 17 181 10 [1,6,0,0,0,0,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 10002 [(36,p 0x42839a41cc4282d46db55544f34518828c2),(91,p 0x42839a41cc3a6ad465755544f34518828c2),(709,p 0x42839a41cc3a6ad465755344f34518828c2),(37,p 0x42839a41cc3a6ad465755344d2c418820c2),(54,p 0x42839a41cc366ad465755344b24418820c2),(37,p 0x42839a41cc366ad46575533cb24418820c2),(36,p 0x41ce325ad455144f3491c318818c2),(55,p 0x107385ad64d13cd2c91c318818c2),(72,p 0x10840631818c6)] ?_
  decide +kernel

end Pure17L181
