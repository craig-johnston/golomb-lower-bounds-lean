import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22317 : Forces 17 181 12 [1,3,0,0,10,9,0,6,0,8,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e612728f34618830c2),(4,p 0x2186184d5a8c96941728e610728f34618830c2),(12,p 0x2186174d5a8c96941524e610728f34518828c2),(8,p 0x2185b64c5a8b94941320e60e728b24418820c2),(4,p 0x42db2c96b50a4a488e73091c318818c2),(2,p 0x42db25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step42694 : Forces 17 181 13 [1,3,11,0,10,9,0,6,0,8,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0b94730939478c41862083102),(4,p 0x10c30c26ad464b4a0b94730839478c41862083102),(12,p 0x10c30ba6ad464b4a0a92730839478c41852082902),(8,p 0x10c2db262d45ca4a0990730739458841842082102),(4,p 0x216d964b5a852524473982108),(2,p 0x216d92d6b12948739c2108)] ?_
  decide +kernel

theorem step42695 : Forces 17 181 13 [1,3,11,12,10,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0b94730939439c8),(4,p 0x10c30c26ad464b4a0b94730839439c8),(12,p 0x10c30ba6ad464b4a0a92730839439c8),(8,p 0x8616d9316a2e52504c839839ca),(4,p 0x10b6cb25ad429292239cc),(2,p 0x10b6c96b5894a439ce)] ?_
  decide +kernel

theorem step42696 : Forces 17 181 13 [1,3,11,0,10,9,12,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(30,p 0x861861416a3662502d2716930a49489041882084102),(418,p 0x86185d356a3262502d2714930a49488c41862083102),(165,p 0x86185d356a2e5a502d2714930949488c41862083102),(1241,p 0x42db2b96b5094a42108),(284,p 0xdb25ad6),(1270,p 0x366318),(284,p 0x6b5a)] ?_
  decide +kernel

theorem step42697 : Forces 17 181 13 [1,3,11,0,10,9,0,6,12,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x861861356a18b48c5a0b94730a39488c41862083102),(512,p 0x861861356a18b48c5a0b94730939478c41862083102),(103,p 0x86185b316a16b48b5a0a94730939478c41862083102),(564,p 0x10b6c96b58739c2108)] ?_
  decide +kernel

theorem step42698 : Forces 17 181 13 [1,3,11,0,10,9,0,6,0,8,12,0,0,0,5,2] [] Required := by
  refine priced 10001 [(415,p 0x86185062c731464c4a0b94730939488c41862083102),(207,p 0x86184e62c6b1464b4a0b94730939478c41862083102),(125,p 0x86184d62c6b145cb4a0a92730839468c41862083102),(373,p 0x42d98c6094a439ce),(291,p 0x3a6b5a)] ?_
  decide +kernel

theorem step42699 : Forces 17 181 13 [1,3,11,0,10,9,0,6,0,8,0,12,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x86141ac4272d464c4a0a94730939488c41862083102),(371,p 0x86141ac3e6ad464c4a0a94730939478c41862083102),(370,p 0x2135ad16b5894a441ce)] ?_
  decide +kernel

theorem step42700 : Forces 17 181 13 [1,3,11,0,10,9,0,6,0,8,0,0,12,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x8507350c272d464c4a0b94730a39488c41862083102),(1,p 0x8507350b66ad45cb4a0a92730839468c41852082902),(1,p 0x8507350b66ad45cb4a0a92730839468a41852082902),(2,p 0xe7385ad6)] ?_
  decide +kernel

theorem step42701 : Forces 17 181 13 [1,3,11,0,10,9,0,6,0,8,0,0,0,12,5,2] [] Required := by
  refine collision 4 6 13 16 19 ?_
  decide +kernel

theorem step22318 : Forces 17 181 12 [1,3,11,0,10,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42695⟩, True.intro⟩, True.intro⟩, step42696⟩, True.intro⟩, step42697⟩, True.intro⟩, step42698⟩, step42699⟩, step42700⟩, step42701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22319 : Forces 17 181 12 [1,3,0,11,10,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(30,p 0x10c30c26ad464c4a0b94730939441c83c618830c2),(61,p 0x10c30c26ad464c4a0b94730939441c834618830c2),(120,p 0x10c30c26ad464c4a0b94730939439c834618830c2),(242,p 0x10c30c26ad464b4a0b94730839439c834618830c2),(91,p 0x10c30ba6ad464b4a0a92730839439c834618830c2),(181,p 0x10c30ba6ad464b4a0a92730839439c834518828c2),(30,p 0x10c2eb662d45cb4a0a92730839439c834518828c2),(61,p 0x10c2db262d45cb4a0990730839439c834518828c2),(121,p 0x8616d9316a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step22320 : Forces 17 181 12 [1,3,0,0,10,9,11,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(284,p 0x10c30c282d46cc4a05a4e2d2614929144818840c2),(190,p 0x10c30c272d464c4a05a4e292614929134618830c2),(95,p 0x10c30ba6ad45cb4a0524e292612928f2c518828c2),(189,p 0x430bac96b515292812938b1c318818c2),(332,p 0x216d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step22321 : Forces 17 181 12 [1,3,0,0,10,9,0,6,11,8,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step22322 : Forces 17 181 12 [1,3,0,0,10,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step22323 : Forces 17 181 12 [1,3,0,0,10,9,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(283,p 0x10c2835884e5a8c98941728e612729134618830c2),(35,p 0x10c2835884d5a8c98941728e612729134618830c2),(35,p 0x10c2835884d5a8c98941728e612728f34618830c2),(283,p 0x10c2835884d5a8c98941528e612728f34618830c2),(35,p 0x10c2835874d5a8c96941528e612728f34618830c2),(106,p 0x10c283586cc5a8b94941524e610728d2c518828c2),(106,p 0x84d6b45ad625292239cc1c318818c2),(460,p 0xe73818c6)] ?_
  decide +kernel

theorem step22324 : Forces 17 181 12 [1,3,0,0,10,9,0,6,0,8,0,0,11,0,5,2] [] Required := by
  refine priced 10000 [(345,p 0x10a0e6a184e5a8c98941728e612729134618830c2),(345,p 0x10a0e6a16cd5a8b96941524e610728d34518828c2),(172,p 0x10a0e6a16cd5a8b96941524e610728d2c518828c2),(172,p 0x84f734cae5ad45494a088e73091c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step42702 : Forces 17 181 13 [1,3,0,0,10,9,0,6,0,8,0,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step42703 : Forces 17 181 13 [1,3,12,0,10,9,0,6,0,8,0,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step42704 : Forces 17 181 13 [1,3,0,12,10,9,0,6,0,8,0,0,0,11,5,2] [] Required := by
  refine priced 9997 [(208,p 0x430c26ad464c4a0b94730939441c834618830c2),(417,p 0x430c26ad464b4a0b94730839439c834618830c2),(208,p 0x430b662d45cb4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step42705 : Forces 17 181 13 [1,3,0,0,10,9,12,6,0,8,0,0,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step42706 : Forces 17 181 13 [1,3,0,0,10,9,0,6,12,8,0,0,0,11,5,2] [] Required := by
  refine collision 7 9 13 16 18 ?_
  decide +kernel

theorem step42707 : Forces 17 181 13 [1,3,0,0,10,9,0,6,0,8,12,0,0,11,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0c58e628c98941728e612729134618830c2),(196,p 0x216cc62cb94941120e60e728d24418820c2),(196,p 0xe98c61325281073891c318818c2),(393,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step42708 : Forces 17 181 13 [1,3,0,0,10,9,0,6,0,8,0,12,0,11,5,2] [] Required := by
  refine priced 10002 [(215,p 0x42835884e5a8c98941728e612729134618830c2),(215,p 0x42835884e5a8c98941528e612729134618830c2),(215,p 0x42835884d5a8c98941528e612728f34618830c2),(108,p 0x4283586cc5a8b96941524e610728d2c518828c2),(215,p 0xd6b45ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step42709 : Forces 17 181 13 [1,3,0,0,10,9,0,6,0,8,0,0,12,11,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2184f5a8c98941728e612729134618830c2),(247,p 0x2174d5a8b96941524e610728d34618830c2),(124,p 0xdb25ad45ca4a0890730d24418820c2),(123,p 0xdb25ad454a4a0890730b1c318818c2),(247,p 0xdae5ad45494a0890730b1c318818c2),(124,p 0xdae5ad45494a088e730b1c318818c2),(123,p 0x32b96b51525281073891c318818c2)] ?_
  decide +kernel

theorem step22325 : Forces 17 181 12 [1,3,0,0,10,9,0,6,0,8,0,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step42702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42703⟩, step42704⟩, True.intro⟩, True.intro⟩, step42705⟩, True.intro⟩, step42706⟩, True.intro⟩, step42707⟩, step42708⟩, step42709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9206 : Forces 17 181 11 [1,3,0,0,10,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22318⟩, step22319⟩, True.intro⟩, True.intro⟩, step22320⟩, True.intro⟩, step22321⟩, True.intro⟩, step22322⟩, step22323⟩, step22324⟩, step22325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9207 : Forces 17 181 11 [1,3,0,0,0,9,10,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(179,p 0x218618505a8d9a940c49c5a4c55144718838c2),(178,p 0x218618505a8c98940c49c5a4c55144718838c2),(357,p 0x10c2eb262d454a4a04a4e3cb24418820c2),(357,p 0x10c2db262d454a4a04a4e3cb24418820c2)] ?_
  decide +kernel

theorem step9208 : Forces 17 181 11 [1,3,0,0,0,9,0,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(543,p 0x2186184d5a862d231682e51cc4cf34618830c2),(109,p 0x218616cc5a862d22d682a51cc44d2c518828c2),(109,p 0x10c2eb262d42d692641cc3cd24418820c2),(109,p 0x10c2eb25ad42d692641cc34d24418820c2),(108,p 0x10c2db25ad42d692641cc34b24418820c2),(109,p 0x85b64b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step22326 : Forces 17 181 12 [1,3,0,0,0,9,0,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51931282e51cc4cf34618830c2),(4,p 0x21861418b1ac5192d282e51cc44f34618830c2),(12,p 0x21861398b1ac5192d282a49cc44f34518828c2),(8,p 0x2185b318b18c51729282641cc3cb24418820c2),(4,p 0x42db2631629292239cc3491c318818c2),(2,p 0x42d98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42710 : Forces 17 181 13 [1,3,11,0,0,9,0,6,0,8,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step42711 : Forces 17 181 13 [1,3,11,12,0,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x86184e62c6b1464c4a0a94731118a40c51862883142),(1111,p 0x85d6cc62ca92941120e61a2948)] ?_
  decide +kernel

theorem step64145 : Forces 17 181 14 [1,3,11,0,12,9,0,6,0,8,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step64146 : Forces 17 181 14 [1,3,11,13,12,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step64147 : Forces 17 181 14 [1,3,11,0,12,9,13,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x430c28316418a366a50312716930a49489041882084102),(2,p 0x10c2d98c58c628b94940949c58841842082102),(2,p 0x10b6c98c58a4a42108),(7,p 0x42d98c6094a42108),(8,p 0x6b5a)] ?_
  decide +kernel

theorem step64148 : Forces 17 181 14 [1,3,11,0,12,9,0,6,13,8,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step64149 : Forces 17 181 14 [1,3,11,0,12,9,0,6,0,8,10,13,0,0,5,2] [] Required := by
  refine priced 84 [(5,p 0x430a0d6106ac6b5464c4a0b94730839478c41862083102),(1,p 0x430a0d6106ac6b5464c4a0a92730839478c41862083102),(2,p 0x216cd6b0992941120e6122106),(2,p 0x2135ad264a504473982108)] ?_
  decide +kernel

theorem step127826 : Forces 17 181 17 [1,3,11,0,12,9,0,6,0,8,10,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127827 : Forces 17 181 17 [1,3,11,16,12,9,0,6,0,8,10,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127828 : Forces 17 181 17 [1,3,11,0,12,9,16,6,0,8,10,0,13,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141cd428316418a366a50312716930a49489041882084102),(1,p 0x850734d9ac58c628b94940949c58841842082102)] ?_
  decide +kernel

theorem step127829 : Forces 17 181 17 [1,3,11,0,12,9,0,6,16,8,10,0,13,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(285,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(572,p 0x850734d9ac58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127830 : Forces 17 181 17 [1,3,11,0,12,9,0,6,0,8,10,16,13,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step127831 : Forces 17 181 17 [1,3,11,0,12,9,0,6,0,8,10,0,13,16,5,2] [] Required := by
  refine collision 4 6 13 15 21 ?_
  decide +kernel

theorem step101187 : Forces 17 181 16 [1,3,11,0,12,9,0,6,0,8,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step127826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127827⟩, True.intro⟩, True.intro⟩, step127828⟩, True.intro⟩, step127829⟩, True.intro⟩, True.intro⟩, step127830⟩, True.intro⟩, step127831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80828 : Forces 17 181 15 [1,3,11,0,12,9,0,6,0,8,10,0,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step101187
  decide +kernel

theorem step64150 : Forces 17 181 14 [1,3,11,0,12,9,0,6,0,8,10,0,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step80828
  decide +kernel

theorem step64151 : Forces 17 181 14 [1,3,11,0,12,9,0,6,0,8,10,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step42712 : Forces 17 181 13 [1,3,11,0,12,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step64145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64146⟩, True.intro⟩, True.intro⟩, step64147⟩, True.intro⟩, step64148⟩, True.intro⟩, True.intro⟩, step64149⟩, step64150⟩, step64151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42713 : Forces 17 181 13 [1,3,11,0,0,9,12,6,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step42714 : Forces 17 181 13 [1,3,11,0,0,9,0,6,12,8,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step42715 : Forces 17 181 13 [1,3,11,0,0,9,0,6,0,8,10,12,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step64152 : Forces 17 181 14 [1,3,11,0,0,9,0,6,0,8,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step64153 : Forces 17 181 14 [1,3,11,13,0,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x42839a85062c73146cc4a0b96731320a41051872883942),(448,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(448,p 0x850734d98c58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step127832 : Forces 17 181 17 [1,3,11,0,13,9,0,6,0,8,10,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127833 : Forces 17 181 17 [1,3,11,16,13,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127834 : Forces 17 181 17 [1,3,11,0,13,9,16,6,0,8,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step127835 : Forces 17 181 17 [1,3,11,0,13,9,0,6,16,8,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step127836 : Forces 17 181 17 [1,3,11,0,13,9,0,6,0,8,10,16,12,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step154971 : Forces 17 181 18 [1,3,11,0,13,9,0,6,0,8,10,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154972 : Forces 17 181 18 [1,3,11,17,13,9,0,6,0,8,10,0,12,16,5,2] [] Required := by
  refine collision 2 4 12 14 28 ?_
  decide +kernel

theorem step154973 : Forces 17 181 18 [1,3,11,0,13,9,17,6,0,8,10,0,12,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154974 : Forces 17 181 18 [1,3,11,0,13,9,0,6,17,8,10,0,12,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154975 : Forces 17 181 18 [1,3,11,0,13,9,0,6,0,8,10,17,12,16,5,2] [] Required := by
  refine collision 9 12 12 16 35 ?_
  decide +kernel

theorem step127837 : Forces 17 181 17 [1,3,11,0,13,9,0,6,0,8,10,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step154971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154972⟩, True.intro⟩, True.intro⟩, step154973⟩, True.intro⟩, step154974⟩, True.intro⟩, True.intro⟩, step154975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101188 : Forces 17 181 16 [1,3,11,0,13,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step127832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127833⟩, True.intro⟩, True.intro⟩, step127834⟩, True.intro⟩, step127835⟩, True.intro⟩, True.intro⟩, step127836⟩, True.intro⟩, step127837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80829 : Forces 17 181 15 [1,3,11,0,13,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step101188
  decide +kernel

theorem step64154 : Forces 17 181 14 [1,3,11,0,13,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step80829
  decide +kernel

theorem step64155 : Forces 17 181 14 [1,3,11,0,0,9,13,6,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x42839a85062c83146cd4a05a4e2d262a89041882083902),(84,p 0x42839a7cd62c6b145cb4a0524e25262268a41842082102),(420,p 0x2141cd366b16318a2e525025272258841842082102),(84,p 0x2141cd366b16318a2e525025271e58841842082102),(336,p 0x10a0e69b358b18c51529281e58841842082102),(85,p 0x10a0e69b318b18c51529281e58841842082102)] ?_
  decide +kernel

theorem step64156 : Forces 17 181 14 [1,3,11,0,0,9,0,6,13,8,10,0,12,0,5,2] [] Required := by
  refine priced 9999 [(613,p 0x42839a85062c6b14318918c41728e62678c41862083102),(153,p 0x10a0e69b318b18c51320e61e58841842082102),(77,p 0x850734d98c59320e61a58841842082102),(153,p 0x850734d98c59120e61a58841842082102),(115,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step64157 : Forces 17 181 14 [1,3,11,0,0,9,0,6,0,8,10,13,12,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x42839a41cc20e590728d98941728e62678c41862083102),(151,p 0x42839a41cc20e590728d98941728e62278c41862083102),(152,p 0x2141cd20e61072cc98941728e62278c41862083102),(303,p 0x2141cd20e61072cc96941728e62278c41862083102)] ?_
  decide +kernel

theorem step64158 : Forces 17 181 14 [1,3,11,0,0,9,0,6,0,8,10,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step42716 : Forces 17 181 13 [1,3,11,0,0,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step64152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64153⟩, step64154⟩, True.intro⟩, step64155⟩, True.intro⟩, step64156⟩, True.intro⟩, True.intro⟩, step64157⟩, True.intro⟩, step64158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42717 : Forces 17 181 13 [1,3,11,0,0,9,0,6,0,8,10,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step22327 : Forces 17 181 12 [1,3,11,0,0,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42711⟩, step42712⟩, True.intro⟩, step42713⟩, True.intro⟩, step42714⟩, True.intro⟩, True.intro⟩, step42715⟩, step42716⟩, step42717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22328 : Forces 17 181 12 [1,3,0,11,0,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c30a0c590628c9894172ce622414834618830c2),(334,p 0x10c309cc58d628c98941728e622414834618830c2),(166,p 0x10c2d98c58c628b94941320e61e314824418820c2),(222,p 0x10c2d98c58c628a94941120e61a314824418820c2),(167,p 0x10c2d98c58c628a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step42718 : Forces 17 181 13 [1,3,0,0,11,9,0,6,0,8,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e612728f34618830c2),(4,p 0x10c30a0c58d628c96941728e610728f34618830c2),(12,p 0x10c309cc58d628c96941524e610728f34518828c2),(8,p 0x10c2d98c58c628b94941320e60e728b24418820c2),(4,p 0x10b6c98c58a4a488e73091c318818c2),(2,p 0x10b6631825290e73891c318818c2)] ?_
  decide +kernel

theorem step64159 : Forces 17 181 14 [1,3,12,0,11,9,0,6,0,8,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step64160 : Forces 17 181 14 [1,3,12,13,11,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step64161 : Forces 17 181 14 [1,3,12,0,11,9,13,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x430c28316418a366a50312716930a49489041882084102),(2,p 0x10c2d98c58c628b94940949c58841842082102),(2,p 0x10b6c98c58a4a42108),(7,p 0x42d98c6094a42108),(8,p 0x6b5a)] ?_
  decide +kernel

theorem step64162 : Forces 17 181 14 [1,3,12,0,11,9,0,6,13,8,10,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x21861358b1ac50c624a94730839468c41862083102),(1,p 0x21861358b1ac50c624a92730839468c41862083102),(1,p 0x42d98c60839c2108),(4,p 0x1d6cc63039ce)] ?_
  decide +kernel

theorem step64163 : Forces 17 181 14 [1,3,12,0,11,9,0,6,0,8,10,13,0,0,5,2] [] Required := by
  refine priced 84 [(5,p 0x430a0d6106ac6b5464c4a0b94730839478c41862083102),(1,p 0x430a0d6106ac6b5464c4a0a92730839478c41862083102),(2,p 0x216cd6b0992941120e6122106),(2,p 0x2135ad264a504473982108)] ?_
  decide +kernel

theorem step80830 : Forces 17 181 15 [1,3,12,0,11,9,0,6,0,8,10,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step80831 : Forces 17 181 15 [1,3,12,14,11,9,0,6,0,8,10,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step80832 : Forces 17 181 15 [1,3,12,0,11,9,14,6,0,8,10,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step80833 : Forces 17 181 15 [1,3,12,0,11,9,0,6,14,8,10,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step80834 : Forces 17 181 15 [1,3,12,0,11,9,0,6,0,8,10,14,13,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0x2141cd20e61072c83946cd4a0c96730a39489041872083902),(381,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(191,p 0x10a0e6907307b9664c4a0b94730839478c41862083102),(95,p 0x2139cd2a525044839858841842082102),(381,p 0x41ce12948839c2108)] ?_
  decide +kernel

theorem step154976 : Forces 17 181 18 [1,3,12,0,11,9,0,6,0,8,10,0,13,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154977 : Forces 17 181 18 [1,3,12,17,11,9,0,6,0,8,10,0,13,14,5,2] [] Required := by
  refine collision 1 4 12 15 32 ?_
  decide +kernel

theorem step154978 : Forces 17 181 18 [1,3,12,0,11,9,17,6,0,8,10,0,13,14,5,2] [] Required := by
  refine collision 5 8 12 15 32 ?_
  decide +kernel

theorem step154979 : Forces 17 181 18 [1,3,12,0,11,9,0,6,17,8,10,0,13,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step154980 : Forces 17 181 18 [1,3,12,0,11,9,0,6,0,8,10,17,13,14,5,2] [] Required := by
  refine collision 10 12 12 14 27 ?_
  decide +kernel

theorem step127838 : Forces 17 181 17 [1,3,12,0,11,9,0,6,0,8,10,0,13,14,5,2] [] Required := by
  refine splitGap ?_ step154976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154977⟩, True.intro⟩, True.intro⟩, step154978⟩, True.intro⟩, step154979⟩, True.intro⟩, True.intro⟩, step154980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101189 : Forces 17 181 16 [1,3,12,0,11,9,0,6,0,8,10,0,13,14,5,2] [] Required := by
  refine advance 0 3 ?_ step127838
  decide +kernel

theorem step80835 : Forces 17 181 15 [1,3,12,0,11,9,0,6,0,8,10,0,13,14,5,2] [] Required := by
  refine advance 1 3 ?_ step101189
  decide +kernel

theorem step64164 : Forces 17 181 14 [1,3,12,0,11,9,0,6,0,8,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step80830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80831⟩, True.intro⟩, True.intro⟩, step80832⟩, True.intro⟩, step80833⟩, True.intro⟩, True.intro⟩, step80834⟩, True.intro⟩, step80835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64165 : Forces 17 181 14 [1,3,12,0,11,9,0,6,0,8,10,0,0,13,5,2] [] Required := by
  refine collision 4 6 13 16 20 ?_
  decide +kernel

theorem step42719 : Forces 17 181 13 [1,3,12,0,11,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step64159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64160⟩, True.intro⟩, True.intro⟩, step64161⟩, True.intro⟩, step64162⟩, True.intro⟩, True.intro⟩, step64163⟩, step64164⟩, step64165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42720 : Forces 17 181 13 [1,3,0,12,11,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10005 [(75,p 0x86185062c6b1464c4a0b94730939441c834618830c2),(99,p 0x86185062c6b1464c4a0b94730939439c834618830c2),(523,p 0x86185062c6b1464b4a0b94730839439c834618830c2),(74,p 0x8616cd62c63145cb4a0a92730839439c834618830c2),(25,p 0x8616cc62c63145cb4a0990730839439c834618830c2),(75,p 0x430b66316318a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step42721 : Forces 17 181 13 [1,3,0,0,11,9,12,6,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step42722 : Forces 17 181 13 [1,3,0,0,11,9,0,6,12,8,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step42723 : Forces 17 181 13 [1,3,0,0,11,9,0,6,0,8,10,12,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x86141ac20d58d6a8c98941728e612728f34618830c2),(494,p 0x86141ac20d58d6a8c96941728e610728f34618830c2),(247,p 0x109ad68a4a488e73091c318818c2),(123,p 0x426b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step42724 : Forces 17 181 13 [1,3,0,0,11,9,0,6,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 9996 [(571,p 0x8507350a0c58e628c98941728e612729134618830c2),(286,p 0x850734d9ac58c628b96941320e610728d2c418820c2),(857,p 0xe73818c6)] ?_
  decide +kernel

theorem step42725 : Forces 17 181 13 [1,3,0,0,11,9,0,6,0,8,10,0,0,12,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0c58e628c98941728e612729134618830c2),(196,p 0x216cc62cb94941120e60e728d24418820c2),(196,p 0xe98c61325281073891c318818c2),(393,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step22329 : Forces 17 181 12 [1,3,0,0,11,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42719⟩, step42720⟩, True.intro⟩, True.intro⟩, step42721⟩, True.intro⟩, step42722⟩, True.intro⟩, True.intro⟩, step42723⟩, step42724⟩, step42725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22330 : Forces 17 181 12 [1,3,0,0,0,9,11,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(198,p 0x10c30a0c590628d9a940c49c5a4c4d144818840c2),(79,p 0x10c30a0c590628c98940b49c5a4c4d13c618830c2),(40,p 0x10c30a0c590628c98940b49c5a4c4d134618830c2),(79,p 0x10c30a0c58e628c98940b49c5a4c45134618830c2),(198,p 0x86174d62c63145ca4a04a4e44d24418820c2),(356,p 0x8616cc62c63145ca4a04a4e3cb24418820c2),(40,p 0x2174c6304a523491c318818c2),(178,p 0x216cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step22331 : Forces 17 181 12 [1,3,0,0,0,9,0,6,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 1000000 [(2445,p 0x10c30a0c590628831231882e59cc5533c718838c2),(6866,p 0x10c30a0c58d6286b1231882e51cc4cf3c618830c2),(37410,p 0x10c30a0c58d628631231882e51cc4cf34618830c2),(447,p 0x86184f62c631431892a51cc4cf34518828c2),(94,p 0x86184e62c631431892a51cc4cf34518828c2),(447,p 0x86184e62c631431892a49cc44f34518828c2),(2469,p 0x86184d62c631431892a49cc3cf34518828c2),(446,p 0x86184d62c631431892a49cc3cf2c518828c2),(20433,p 0x86184d62c631431892a49cc3cd2c518828c2),(518,p 0x430c26316318a2649cc3cd24418820c2),(5478,p 0x430b66316318a2641cc3cb24418820c2),(20363,p 0x2185b318b2639cc3cb24418820c2),(14837,p 0x85b318c1e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step22332 : Forces 17 181 12 [1,3,0,0,0,9,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(96,p 0x10c2835841ab20d51b31282e59cc4513c618830c2),(95,p 0x10c2835841ab20d51b31282e59cc45134618830c2),(96,p 0x10c2835841ab1cd51931282e59cc45134618830c2),(191,p 0x10c2835841ab1ad51931282e51cc45134618830c2),(192,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(96,p 0x109ad69525282241cc34924418820c2),(191,p 0x426b5a29292239cc3491c318818c2),(143,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42726 : Forces 17 181 13 [1,3,0,0,0,9,0,6,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51931282e51cc4cf34618830c2),(4,p 0x10a0e6a1418b1ac5192d282e51cc44f34618830c2),(12,p 0x10a0e6a1398b1ac5192d282a49cc44f34518828c2),(8,p 0x10a0e69b318b18c51729282641cc3cb24418820c2),(4,p 0x41ce32631629292239cc3491c318818c2),(2,p 0x41ce18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step64166 : Forces 17 181 14 [1,3,12,0,0,9,0,6,0,8,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step64167 : Forces 17 181 14 [1,3,12,13,0,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x42839a85062c73146cc4a0b96731320a41051872883942),(448,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(448,p 0x850734d98c58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step80836 : Forces 17 181 15 [1,3,12,0,13,9,0,6,0,8,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step80837 : Forces 17 181 15 [1,3,12,14,13,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step80838 : Forces 17 181 15 [1,3,12,0,13,9,14,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10007 [(278,p 0x2141cd428316418a366a502d2716930b49489041882084102),(278,p 0x2141cd428316358a3262502d2714930949478c41862083102),(833,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step80839 : Forces 17 181 15 [1,3,12,0,13,9,0,6,14,8,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step80840 : Forces 17 181 15 [1,3,12,0,13,9,0,6,0,8,10,14,11,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0x2141cd20e61072c83946cd4a0c96730a39489041872083902),(381,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(191,p 0x10a0e6907307b9664c4a0b94730839478c41862083102),(95,p 0x2139cd2a525044839858841842082102),(381,p 0x41ce12948839c2108)] ?_
  decide +kernel

theorem step154981 : Forces 17 181 18 [1,3,12,0,13,9,0,6,0,8,10,0,11,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154982 : Forces 17 181 18 [1,3,12,17,13,9,0,6,0,8,10,0,11,14,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step154983 : Forces 17 181 18 [1,3,12,0,13,9,17,6,0,8,10,0,11,14,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step154984 : Forces 17 181 18 [1,3,12,0,13,9,0,6,17,8,10,0,11,14,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step154985 : Forces 17 181 18 [1,3,12,0,13,9,0,6,0,8,10,17,11,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step127839 : Forces 17 181 17 [1,3,12,0,13,9,0,6,0,8,10,0,11,14,5,2] [] Required := by
  refine splitGap ?_ step154981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154982⟩, True.intro⟩, True.intro⟩, step154983⟩, True.intro⟩, step154984⟩, True.intro⟩, True.intro⟩, step154985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101190 : Forces 17 181 16 [1,3,12,0,13,9,0,6,0,8,10,0,11,14,5,2] [] Required := by
  refine advance 0 3 ?_ step127839
  decide +kernel

theorem step80841 : Forces 17 181 15 [1,3,12,0,13,9,0,6,0,8,10,0,11,14,5,2] [] Required := by
  refine advance 1 3 ?_ step101190
  decide +kernel

theorem step64168 : Forces 17 181 14 [1,3,12,0,13,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step80836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80837⟩, True.intro⟩, True.intro⟩, step80838⟩, True.intro⟩, step80839⟩, True.intro⟩, True.intro⟩, step80840⟩, True.intro⟩, step80841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64169 : Forces 17 181 14 [1,3,12,0,0,9,13,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x42839a85062c83146cd4a05a4e2d262a89041882083902),(84,p 0x42839a7cd62c6b145cb4a0524e25262268a41842082102),(420,p 0x2141cd366b16318a2e525025272258841842082102),(84,p 0x2141cd366b16318a2e525025271e58841842082102),(336,p 0x10a0e69b358b18c51529281e58841842082102),(85,p 0x10a0e69b318b18c51529281e58841842082102)] ?_
  decide +kernel

theorem step64170 : Forces 17 181 14 [1,3,12,0,0,9,0,6,13,8,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(613,p 0x42839a85062c6b14318918c41728e62678c41862083102),(153,p 0x10a0e69b318b18c51320e61e58841842082102),(77,p 0x850734d98c59320e61a58841842082102),(153,p 0x850734d98c59120e61a58841842082102),(115,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step64171 : Forces 17 181 14 [1,3,12,0,0,9,0,6,0,8,10,13,11,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x42839a41cc20e590728d98941728e62678c41862083102),(151,p 0x42839a41cc20e590728d98941728e62278c41862083102),(152,p 0x2141cd20e61072cc98941728e62278c41862083102),(303,p 0x2141cd20e61072cc96941728e62278c41862083102)] ?_
  decide +kernel

theorem step64172 : Forces 17 181 14 [1,3,12,0,0,9,0,6,0,8,10,0,11,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step42727 : Forces 17 181 13 [1,3,12,0,0,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step64166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64167⟩, step64168⟩, True.intro⟩, step64169⟩, True.intro⟩, step64170⟩, True.intro⟩, True.intro⟩, step64171⟩, True.intro⟩, step64172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42728 : Forces 17 181 13 [1,3,0,12,0,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(290,p 0x8507350a0c58e628c96941728e622414834618830c2),(290,p 0x85073509ec58d628c96941728e622414834618830c2),(72,p 0x850734d9ac58c628b96941320e61e314824418820c2),(145,p 0x850734d9ac58c628b96941320e61a314824418820c2),(73,p 0x850734d9ac58c628b94941320e61a314824418820c2),(144,p 0x850734d9ac58c628b94941120e61a294824418820c2),(73,p 0x850734d98c58c628b94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step64173 : Forces 17 181 14 [1,3,0,0,12,9,0,6,0,8,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e612728f34618830c2),(4,p 0x8507350a0c58d628c96941728e610728f34618830c2),(12,p 0x85073509cc58d628c96941524e610728f34518828c2),(8,p 0x850734d98c58c628b94941320e60e728b24418820c2),(4,p 0x10738c98c58a4a488e73091c318818c2),(2,p 0x10738631825290e73891c318818c2)] ?_
  decide +kernel

theorem step80842 : Forces 17 181 15 [1,3,13,0,12,9,0,6,0,8,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step80843 : Forces 17 181 15 [1,3,13,14,12,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step80844 : Forces 17 181 15 [1,3,13,0,12,9,14,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10007 [(278,p 0x2141cd428316418a366a502d2716930b49489041882084102),(278,p 0x2141cd428316358a3262502d2714930949478c41862083102),(833,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step80845 : Forces 17 181 15 [1,3,13,0,12,9,0,6,14,8,10,0,11,0,5,2] [] Required := by
  refine priced 303 [(18,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(4,p 0x85073509ac58c628a94730939478c41862083102),(2,p 0x41ce3263164473982108),(15,p 0x41ce18c60739c2108)] ?_
  decide +kernel

theorem step80846 : Forces 17 181 15 [1,3,13,0,12,9,0,6,0,8,10,14,11,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0x2141cd20e61072c83946cd4a0c96730a39489041872083902),(381,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(191,p 0x10a0e6907307b9664c4a0b94730839478c41862083102),(95,p 0x2139cd2a525044839858841842082102),(381,p 0x41ce12948839c2108)] ?_
  decide +kernel

theorem step80847 : Forces 17 181 15 [1,3,13,0,12,9,0,6,0,8,10,0,11,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step64174 : Forces 17 181 14 [1,3,13,0,12,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step80842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80843⟩, True.intro⟩, True.intro⟩, step80844⟩, True.intro⟩, step80845⟩, True.intro⟩, True.intro⟩, step80846⟩, True.intro⟩, step80847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64175 : Forces 17 181 14 [1,3,0,13,12,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a85062c6b1464b4a0b94730839439c834618830c2),(333,p 0x2141cd366316318a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step64176 : Forces 17 181 14 [1,3,0,0,12,9,13,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 5002 [(145,p 0x42839a85062c83146cd4a05a4e2d2616929144818840c2),(145,p 0x42839a85062c6b1464c4a05a4e292612928f34618830c2),(217,p 0x839c318c1294891c318818c2)] ?_
  decide +kernel

theorem step64177 : Forces 17 181 14 [1,3,0,0,12,9,0,6,13,8,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step64178 : Forces 17 181 14 [1,3,0,0,12,9,0,6,0,8,10,13,11,0,5,2] [] Required := by
  refine priced 9996 [(102,p 0x42839a41cc20e58f728c98941728e61272913c618830c2),(204,p 0x2141cd20e61072cc98941728e612728f34618830c2),(170,p 0x2141cd20e61072cc98941728e610728f34618830c2),(102,p 0x10a0e690730b96941524e610728d34518828c2),(136,p 0x10a0e690730b96941524e610728d2c518828c2),(68,p 0x850734b94941320e60e728b24418820c2),(102,p 0x850734a94941320e60e728b24418820c2),(68,p 0x42839a54a4a0890730b24418820c2),(170,p 0x839c25291073891c318818c2)] ?_
  decide +kernel

theorem step64179 : Forces 17 181 14 [1,3,0,0,12,9,0,6,0,8,10,0,11,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step42729 : Forces 17 181 13 [1,3,0,0,12,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step64173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64174⟩, step64175⟩, True.intro⟩, True.intro⟩, step64176⟩, True.intro⟩, step64177⟩, True.intro⟩, True.intro⟩, step64178⟩, True.intro⟩, step64179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42730 : Forces 17 181 13 [1,3,0,0,0,9,12,6,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step42731 : Forces 17 181 13 [1,3,0,0,0,9,0,6,12,8,10,0,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step42732 : Forces 17 181 13 [1,3,0,0,0,9,0,6,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 9996 [(102,p 0x850734839841cb1ee51931282e51cc4d13c618830c2),(204,p 0x42839a41cc20e59931282e51cc4cf34618830c2),(170,p 0x42839a41cc20e59931282e51cc44f34618830c2),(102,p 0x2141cd20e6172d282a49cc44d34518828c2),(136,p 0x2141cd20e6172d282a49cc44d2c518828c2),(68,p 0x10a0e69729282641cc3cb24418820c2),(102,p 0x10a0e69529282641cc3cb24418820c2),(68,p 0x10a0e69529282241cc34b24418820c2),(170,p 0x20e7094a441ce2c91c318818c2)] ?_
  decide +kernel

theorem step42733 : Forces 17 181 13 [1,3,0,0,0,9,0,6,0,8,10,0,11,12,5,2] [] Required := by
  refine priced 10002 [(236,p 0x21418b1ec51931282e51cc4d134618830c2),(158,p 0x21418b1cc5192d282e51cc45134618830c2),(157,p 0x21398b1ac5172d282a49cc44d34518828c2),(158,p 0xd98c59729282241cc34d24418820c2),(630,p 0xd98c59529282241cc34b24318818c2),(78,p 0x18c6094a439ce3491c318818c2)] ?_
  decide +kernel

theorem step22333 : Forces 17 181 12 [1,3,0,0,0,9,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step42726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42727⟩, step42728⟩, step42729⟩, True.intro⟩, step42730⟩, True.intro⟩, step42731⟩, True.intro⟩, True.intro⟩, step42732⟩, True.intro⟩, step42733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22334 : Forces 17 181 12 [1,3,0,0,0,9,0,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step9209 : Forces 17 181 11 [1,3,0,0,0,9,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22327⟩, step22328⟩, step22329⟩, True.intro⟩, step22330⟩, True.intro⟩, step22331⟩, True.intro⟩, True.intro⟩, step22332⟩, step22333⟩, step22334⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
