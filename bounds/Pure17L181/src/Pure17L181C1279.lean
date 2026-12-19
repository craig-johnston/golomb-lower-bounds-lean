import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13554 : Forces 17 181 11 [1,6,0,0,0,0,0,8,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262505d54cf34618830c2),(4,p 0x430a0d621356a325a505d544f34618830c2),(12,p 0x430a0d61d356a325a5055344f34518828c2),(8,p 0x4309ad619316a2e52504d13cb24418820c2),(4,p 0x426b5a64b5a8525244f3491c318818c2),(2,p 0x109ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step30821 : Forces 17 181 12 [1,6,10,0,0,0,0,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282eaa678c41862083102),(4,p 0x218506b109ab5192d282eaa278c41862083102),(12,p 0x218506b0e9ab5192d282a9a278c41852082902),(8,p 0x2184d6b0c98b51729282689e58841842082102),(4,p 0x2135ad325ad429292279a2108),(2,p 0x84d6b45ad625291e6962108)] ?_
  decide +kernel

theorem step30822 : Forces 17 181 12 [1,6,10,11,0,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c9694154d11ca40c51852882942),(769,p 0x85b35ac325ad45494a089e314a)] ?_
  decide +kernel

theorem step30823 : Forces 17 181 12 [1,6,10,0,11,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(127,p 0x10c283588505a8d98941954a31488e41872083902),(506,p 0x10c283586cd5a8c9694154c831468c41852082902),(253,p 0x10c283586cd5a8c96941544831468c41852082902),(253,p 0x109ad6992d6a1494913c63142108),(253,p 0x3dce1e318c)] ?_
  decide +kernel

theorem step56154 : Forces 17 181 13 [1,6,10,0,0,11,0,8,0,4,0,9,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56155 : Forces 17 181 13 [1,6,10,12,0,11,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x10ba6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step56156 : Forces 17 181 13 [1,6,10,0,12,11,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x86141ac4282d46cc4a0c96730a39489041872083902),(1,p 0x86141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x86141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step56157 : Forces 17 181 13 [1,6,10,0,0,11,12,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(209,p 0x86141ac366ad464b4a0524e29262268c41852082902),(208,p 0x86141ac366ad464b4a0524e25262268a41852082902),(417,p 0x2184d6b0c98b51529281e58841842082102),(208,p 0x2135ad2e5ad42529162108)] ?_
  decide +kernel

theorem step56158 : Forces 17 181 13 [1,6,10,0,0,11,0,8,12,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56159 : Forces 17 181 13 [1,6,10,0,0,11,0,8,0,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step56160 : Forces 17 181 13 [1,6,10,0,0,11,0,8,0,4,0,9,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56161 : Forces 17 181 13 [1,6,10,0,0,11,0,8,0,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30824 : Forces 17 181 12 [1,6,10,0,0,11,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step56154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56155⟩, step56156⟩, True.intro⟩, step56157⟩, True.intro⟩, step56158⟩, True.intro⟩, step56159⟩, True.intro⟩, step56160⟩, step56161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30825 : Forces 17 181 12 [1,6,10,0,0,0,11,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 999997 [(13123,p 0x10c283588505a8d98940c49cbaa89041872083902),(22310,p 0x10c283586cd5a8c96940a49c9a278c41852082902),(43307,p 0x10c283586cd5a8c96940a49c9a268a41852082902),(10499,p 0x86135ac3262d454a4a089e58841842082102),(7874,p 0x85f35ac3262d454a4a089a58841842082102),(34121,p 0x84d6b4b96b5094a47962108),(2624,p 0x426b5a5cb5a86962108)] ?_
  decide +kernel

theorem step30826 : Forces 17 181 12 [1,6,10,0,0,0,0,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x10c283586cd5a862d231682eaa278c41862083102),(47,p 0x10c283586cd5a862d231682eaa268a41852082902),(375,p 0x10c283586cd5a862d231682aaa268a41852082902),(94,p 0x10c283586cd5a862d231682a89a68a41842082102),(657,p 0x426b5a2d6b1e6962108)] ?_
  decide +kernel

theorem step30827 : Forces 17 181 12 [1,6,10,0,0,0,0,8,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 200 [(3,p 0x10c2835841ab20d519312832aa688e41862083102),(2,p 0x10c2835841ab1cd51931282eaa688c41862083102),(1,p 0x10c2835841ab1ad51931282eaa688c41862083102),(6,p 0x10c2835841ab1ad51931282eaa278c41862083102),(2,p 0x10c2835841ab1ad51931282e9a268c41852082902),(2,p 0x109ad69525282289658841842082102),(5,p 0x426b5a2529226962108)] ?_
  decide +kernel

theorem step30828 : Forces 17 181 12 [1,6,10,0,0,0,0,8,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10003 [(16,p 0x10a0e6907310a0b51b352832ba688e41862083102),(24,p 0x10a0e6907310a0b51b31282eaa278c41852082902),(730,p 0x10a0e690730e9ab5192d282a9a278c41852082902),(24,p 0x10a0e690730e9ab5192d282a9a268c41852082902),(199,p 0x10a0e690730d9ab5172d282a9a258a41842082102),(8,p 0x10a0e690730d9ab51729282689a48841842082102),(47,p 0x2d6b22318c)] ?_
  decide +kernel

theorem step30829 : Forces 17 181 12 [1,6,10,0,0,0,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step13555 : Forces 17 181 11 [1,6,10,0,0,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step30821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30822⟩, step30823⟩, step30824⟩, step30825⟩, True.intro⟩, step30826⟩, True.intro⟩, step30827⟩, True.intro⟩, step30828⟩, step30829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13556 : Forces 17 181 11 [1,6,0,10,0,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 84 [(1,p 0x218506b10a0b519312832aa2414834618830c2),(2,p 0x218506b109ab51931282eaa2414834618830c2),(1,p 0x218506b0e9ab5192d282a9a2394834518828c2),(2,p 0x218506b0d98b5192d282a9a2394834518828c2),(2,p 0x2184d6b0c98b51529282689a294824418820c2),(1,p 0x2174d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step13557 : Forces 17 181 11 [1,6,0,0,10,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(8,p 0x218506b10a0b51b312832b94629144718838c2),(342,p 0x218506b10a0b51931282ea9462913c618830c2),(214,p 0x218506b0d98b5192d282a990628d34518828c2),(61,p 0x218506b0d98b5192d282a890628d34518828c2),(213,p 0x218506b0d98b5192d282a890628d2c518828c2),(61,p 0x10738b96b50a4a488c63091c318818c2),(53,p 0x7b9c3c631818c6),(69,p 0x1ce70739c18c6)] ?_
  decide +kernel

theorem step30830 : Forces 17 181 12 [1,6,0,0,0,10,0,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step56162 : Forces 17 181 13 [1,6,11,0,0,10,0,8,0,4,0,9,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56163 : Forces 17 181 13 [1,6,11,12,0,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x10ba6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step56164 : Forces 17 181 13 [1,6,11,0,12,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x86141ac4282d46cc4a0c96730a39489041872083902),(1,p 0x86141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x86141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step56165 : Forces 17 181 13 [1,6,11,0,0,10,12,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(209,p 0x86141ac366ad464b4a0524e29262268c41852082902),(208,p 0x86141ac366ad464b4a0524e25262268a41852082902),(417,p 0x2184d6b0c98b51529281e58841842082102),(208,p 0x2135ad2e5ad42529162108)] ?_
  decide +kernel

theorem step56166 : Forces 17 181 13 [1,6,11,0,0,10,0,8,12,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x86141ac366ad4316916b41528e62268c41852082902),(477,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step56167 : Forces 17 181 13 [1,6,11,0,0,10,0,8,0,4,12,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x2135ad1294911ce6162108)] ?_
  decide +kernel

theorem step56168 : Forces 17 181 13 [1,6,11,0,0,10,0,8,0,4,0,9,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56169 : Forces 17 181 13 [1,6,11,0,0,10,0,8,0,4,0,9,0,12,3,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step30831 : Forces 17 181 12 [1,6,11,0,0,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step56162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56163⟩, step56164⟩, True.intro⟩, step56165⟩, True.intro⟩, step56166⟩, True.intro⟩, step56167⟩, True.intro⟩, step56168⟩, step56169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30832 : Forces 17 181 12 [1,6,0,11,0,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(59,p 0x10c2835884f5a8c98941728e62241483c618830c2),(137,p 0x10c2835884f5a8c98941728e622414834618830c2),(58,p 0x10c2835874d5a8c98941728e622414834618830c2),(196,p 0x10c2835874d5a8c98941528e622394834518828c2),(39,p 0x10c283586cd5a8c98941528e622394834518828c2),(255,p 0x10c283586cd5a8c96941524e622394834518828c2),(332,p 0x10be6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step30833 : Forces 17 181 12 [1,6,0,0,11,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x10c283588505a8c98941728e61472913c618830c2),(384,p 0x10c283586cd5a8c96941524e610728f34518828c2),(769,p 0xe73818c6)] ?_
  decide +kernel

theorem step30834 : Forces 17 181 12 [1,6,0,0,0,10,11,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 4999 [(169,p 0x10c283588505a8d98940c49c5a4c55144718838c2),(19,p 0x10c283586cd5a8c96940a49c524c44d2c418820c2),(19,p 0x10c2835864c5a8b94940a49c4a4c44d2c418820c2),(94,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(150,p 0x86135ac3262d454a4a04a4e3cb24418820c2),(94,p 0x4309ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step30835 : Forces 17 181 12 [1,6,0,0,0,10,0,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(162,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(65,p 0x10c283586cd5a862d231682a51cc44f34618830c2),(130,p 0x10c283586cd5a862d231682a51cc44d34518828c2),(421,p 0x10c283586cd5a862d231682a51cc3cd34518828c2),(65,p 0x10c283586cc5a862d231682a51cc3cd34518828c2),(129,p 0x86141ac3262d42d692a51cc3cd24418820c2),(114,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30836 : Forces 17 181 12 [1,6,0,0,0,10,0,8,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 10002 [(227,p 0x10c2835841ab20d51b31283259cc4d13c618830c2),(228,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(227,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(227,p 0x426b5a29292239cc3491c318818c2),(455,p 0x39ce1218c6)] ?_
  decide +kernel

theorem step30837 : Forces 17 181 12 [1,6,0,0,0,10,0,8,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(231,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(19,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(501,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(20,p 0x10a0e690730d9ab51729282a49cc44d24418820c2),(135,p 0x10a0e690730d9ab51729282641cc3cb24418820c2),(19,p 0x10a0e690730c98b51729282641cc3cb24418820c2),(77,p 0x850734c98b51729282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step56170 : Forces 17 181 13 [1,6,0,0,0,10,0,8,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step73418 : Forces 17 181 14 [1,6,12,0,0,10,0,8,0,4,0,9,0,11,3,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73419 : Forces 17 181 14 [1,6,12,13,0,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step73420 : Forces 17 181 14 [1,6,12,0,13,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10001 [(370,p 0x2141ac4282d46cc4a0b94730a39488e41862083102),(257,p 0x2141ac366ad464b4a0a94730839478c41862083102),(85,p 0x2141ac366ad464b4a0a94730839468c41852082902),(29,p 0x2141ac3262d45ca4a0a90730839468a41842082102),(57,p 0x6b5a5cb5a852524473982108)] ?_
  decide +kernel

theorem step117418 : Forces 17 181 16 [1,6,12,0,0,10,13,8,0,4,0,9,0,11,3,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step117419 : Forces 17 181 16 [1,6,12,15,0,10,13,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 9997 [(53,p 0x10a0d621416a366250312716931520a41051872883942),(214,p 0x10a0d6213d6a3262502d2714931120a40e51862883142),(375,p 0x10a0d61b356a325a5029271493111ca40c51852882942),(534,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step117420 : Forces 17 181 16 [1,6,12,0,15,10,13,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10001 [(385,p 0x10a0d621416a3262502d2714930a49488e41862083102),(384,p 0x8506b0d9ab5192d2814938a49878c41852082902)] ?_
  decide +kernel

theorem step117421 : Forces 17 181 16 [1,6,12,0,0,10,13,8,15,4,0,9,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117422 : Forces 17 181 16 [1,6,12,0,0,10,13,8,0,4,15,9,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step117423 : Forces 17 181 16 [1,6,12,0,0,10,13,8,0,4,0,9,15,11,3,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step92894 : Forces 17 181 15 [1,6,12,0,0,10,13,8,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117419⟩, step117420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117421⟩, True.intro⟩, step117422⟩, True.intro⟩, step117423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73421 : Forces 17 181 14 [1,6,12,0,0,10,13,8,0,4,0,9,0,11,3,2] [] Required := by
  refine advance 13 15 ?_ step92894
  decide +kernel

theorem step73422 : Forces 17 181 14 [1,6,12,0,0,10,0,8,13,4,0,9,0,11,3,2] [] Required := by
  refine priced 5000 [(184,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(184,p 0x2141ac366ad4316916b41528e62268c41852082902),(92,p 0x2141ac3662d4316916b41524e61e68a41842082102),(31,p 0x84d6b0c98b51120e61a58841842082102),(153,p 0xd6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step73423 : Forces 17 181 14 [1,6,12,0,0,10,0,8,0,4,13,9,0,11,3,2] [] Required := by
  refine priced 10003 [(363,p 0x2141ac20d5906a8c9894172ce62688e41862083102),(259,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(155,p 0x84d6b0b94941120e61a58841842082102),(52,p 0x35ad2a4a504483986922106)] ?_
  decide +kernel

theorem step73424 : Forces 17 181 14 [1,6,12,0,0,10,0,8,0,4,0,9,13,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56171 : Forces 17 181 13 [1,6,12,0,0,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step73418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73419⟩, step73420⟩, True.intro⟩, step73421⟩, True.intro⟩, step73422⟩, True.intro⟩, step73423⟩, True.intro⟩, step73424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56172 : Forces 17 181 13 [1,6,0,12,0,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10003 [(175,p 0x4283588505a8c98941728e62641483c618830c2),(176,p 0x42835884d5a8c98941728e622394834618830c2),(351,p 0x4283586cd5a8c96941528e622394834518828c2),(263,p 0x426b5864c5a8a94941120e61a294824418820c2),(88,p 0x6b5a64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step56173 : Forces 17 181 13 [1,6,0,0,12,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56174 : Forces 17 181 13 [1,6,0,0,0,10,12,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10004 [(302,p 0x4283588505a8d98940c49c5a4c55144718838c2),(116,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(46,p 0x2141ac3262d45ca4a0524e44d24418820c2),(278,p 0x2139ac3262d45ca4a04a4e3cb24418820c2),(47,p 0x109cd619316a2a52503cb24418820c2),(278,p 0x109ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step56175 : Forces 17 181 13 [1,6,0,0,0,10,0,8,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 8 10 13 16 16 ?_
  decide +kernel

theorem step56176 : Forces 17 181 13 [1,6,0,0,0,10,0,8,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

theorem step56177 : Forces 17 181 13 [1,6,0,0,0,10,0,8,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30838 : Forces 17 181 12 [1,6,0,0,0,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step56170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56171⟩, step56172⟩, step56173⟩, True.intro⟩, step56174⟩, True.intro⟩, step56175⟩, True.intro⟩, step56176⟩, True.intro⟩, step56177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13558 : Forces 17 181 11 [1,6,0,0,0,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step30830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30831⟩, step30832⟩, step30833⟩, True.intro⟩, step30834⟩, True.intro⟩, step30835⟩, True.intro⟩, step30836⟩, True.intro⟩, step30837⟩, step30838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13559 : Forces 17 181 11 [1,6,0,0,0,0,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9996 [(91,p 0x218506b10a0b51b312818939755144718838c2),(68,p 0x218506b10a0b51931281893954d13c618830c2),(547,p 0x218506b0d9ab5192d2814939344f2c518828c2),(68,p 0x218506b0d9ab5192d2814939344d2c518828c2),(114,p 0x2184d6b0c98b51529281293913cb24418820c2),(46,p 0x10c26b5864c5a8a94941134b24418820c2),(23,p 0x10ba6b5864c5a8a94941134b24418820c2),(341,p 0x109ad6972d6a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step13560 : Forces 17 181 11 [1,6,0,0,0,0,0,8,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a462d05553cd34518828c2)] ?_
  decide +kernel

theorem step13561 : Forces 17 181 11 [1,6,0,0,0,0,0,8,0,4,10,9,0,0,3,2] [] Required := by
  refine priced 10001 [(169,p 0x218506b0835641aa3262506574d144618830c2),(42,p 0x218506b0835641aa32625065745144618830c2),(43,p 0x218506b0835635aa32625065544f34618830c2),(169,p 0x218506b0835635aa3262505d544f34618830c2),(84,p 0x218506b0835635aa325a505d544f34618830c2),(43,p 0x218506b0835635aa325a505d344f34518828c2),(127,p 0x218506b0735635aa325a5055344f34518828c2),(42,p 0x218506b0735635aa325a5055344d2c518828c2),(169,p 0x2135ad2a4a5044d2c924318818c2),(190,p 0x84d6b44a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step13562 : Forces 17 181 11 [1,6,0,0,0,0,0,8,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 10001 [(42,p 0x2141cd20e621416a366a5065755134618830c2),(21,p 0x2141cd20e621416a366a505d544f34518828c2),(734,p 0x2141cd20e61d356a325a5055344f34518828c2),(21,p 0x2141cd20e61d356a325a5055344d2c518828c2),(167,p 0x2141cd20e61b356a2e525055344b24418820c2)] ?_
  decide +kernel

theorem step30839 : Forces 17 181 12 [1,6,0,0,0,0,0,8,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step56178 : Forces 17 181 13 [1,6,11,0,0,0,0,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa678c41862083102),(4,p 0x8506b109ab5192d282eaa278c41862083102),(12,p 0x8506b0e9ab5192d282a9a278c41852082902),(8,p 0x84d6b0c98b51729282689e58841842082102),(4,p 0x35ad325ad429292279a2108),(2,p 0xd6b45ad625291e6962108)] ?_
  decide +kernel

theorem step56179 : Forces 17 181 13 [1,6,11,12,0,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 5001 [(435,p 0x4283586cc5a8b94941544f18a40a51852882942),(217,p 0x74d6b0c98b51729282279a2948),(435,p 0xd6b4c96b50a4a489e314a)] ?_
  decide +kernel

theorem step56180 : Forces 17 181 13 [1,6,11,0,12,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(189,p 0x4283588505a8d98941954a31488e41862083102),(754,p 0x4283586cc5a8c96941544831468a41852082902),(378,p 0x5ad63c63182108),(377,p 0x1e318c)] ?_
  decide +kernel

theorem step92895 : Forces 17 181 15 [1,6,11,0,0,12,0,8,0,4,0,9,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92896 : Forces 17 181 15 [1,6,11,14,0,12,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac3e6ad464c4a0a9473111ca40c51862883142),(1282,p 0x426b5864c5a8a94941120e61a3148),(513,p 0x6b5a64b5a8a92941120e61a2948),(257,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step92897 : Forces 17 181 15 [1,6,11,0,14,12,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac366ad464b4a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step148556 : Forces 17 181 17 [1,6,11,0,0,12,14,8,0,4,0,9,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148557 : Forces 17 181 17 [1,6,11,16,0,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step177601 : Forces 17 181 20 [1,6,11,0,16,12,14,8,0,4,0,9,0,10,3,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177602 : Forces 17 181 20 [1,6,11,19,16,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 5 [(1,p 0x109ad619316a2a5250),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177603 : Forces 17 181 20 [1,6,11,0,16,12,14,8,19,4,0,9,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61b356a18b48b5a068a41852082902),(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step177604 : Forces 17 181 20 [1,6,11,0,16,12,14,8,0,4,19,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step177605 : Forces 17 181 20 [1,6,11,0,16,12,14,8,0,4,0,9,19,10,3,2] [] Required := by
  refine collision 5 8 12 16 34 ?_
  decide +kernel

theorem step176537 : Forces 17 181 19 [1,6,11,0,16,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step177601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177603⟩, True.intro⟩, step177604⟩, True.intro⟩, step177605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169846 : Forces 17 181 18 [1,6,11,0,16,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 0 3 ?_ step176537
  decide +kernel

theorem step148558 : Forces 17 181 17 [1,6,11,0,16,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 1 3 ?_ step169846
  decide +kernel

theorem step148559 : Forces 17 181 17 [1,6,11,0,0,12,14,8,16,4,0,9,0,10,3,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a862d22d682278c41852082902),(769,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step148560 : Forces 17 181 17 [1,6,11,0,0,12,14,8,0,4,16,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step148561 : Forces 17 181 17 [1,6,11,0,0,12,14,8,0,4,0,9,16,10,3,2] [] Required := by
  refine collision 5 7 12 14 26 ?_
  decide +kernel

theorem step117424 : Forces 17 181 16 [1,6,11,0,0,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step148556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148557⟩, step148558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148559⟩, True.intro⟩, step148560⟩, True.intro⟩, step148561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92898 : Forces 17 181 15 [1,6,11,0,0,12,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117424
  decide +kernel

theorem step92899 : Forces 17 181 15 [1,6,11,0,0,12,0,8,14,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step92900 : Forces 17 181 15 [1,6,11,0,0,12,0,8,0,4,14,9,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step92901 : Forces 17 181 15 [1,6,11,0,0,12,0,8,0,4,0,9,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73425 : Forces 17 181 14 [1,6,11,0,0,12,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step92895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92896⟩, step92897⟩, True.intro⟩, step92898⟩, True.intro⟩, step92899⟩, True.intro⟩, step92900⟩, True.intro⟩, step92901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56181 : Forces 17 181 13 [1,6,11,0,0,12,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73425
  decide +kernel

theorem step56182 : Forces 17 181 13 [1,6,11,0,0,0,12,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step56183 : Forces 17 181 13 [1,6,11,0,0,0,0,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(136,p 0x42835884d5a862d231682eaa678c41862083102),(137,p 0x42835884d5a862d22d682eaa278c41862083102),(409,p 0x42835874d5a862d22d682a9a278c41852082902),(273,p 0x2135ac3262d42d692689e58841842082102),(136,p 0x1ad6992d6a2279a2108),(454,p 0x6b5a2d6b1e6962108)] ?_
  decide +kernel

theorem step56184 : Forces 17 181 13 [1,6,11,0,0,0,0,8,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a25291e6962108)] ?_
  decide +kernel

theorem step56185 : Forces 17 181 13 [1,6,11,0,0,0,0,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa678c41862083102),(4,p 0x109ab5192d282eaa278c41862083102),(12,p 0xe9ab5192d282a9a278c41852082902),(8,p 0xc98b51729282689e58841842082102),(4,p 0x325ad429292279a2108),(2,p 0x5ad625291e6962108)] ?_
  decide +kernel

theorem step30840 : Forces 17 181 12 [1,6,11,0,0,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step56178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56179⟩, step56180⟩, step56181⟩, step56182⟩, True.intro⟩, step56183⟩, True.intro⟩, step56184⟩, True.intro⟩, step56185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30841 : Forces 17 181 12 [1,6,0,11,0,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10002 [(154,p 0x8506b10a0b519312832aa241483c618830c2),(154,p 0x8506b0e9ab51931282aaa2394834518828c2),(154,p 0x8506b0e9ab5192d282aaa2394834518828c2),(307,p 0x8506b0d9ab5192d282a9a2394834518828c2),(193,p 0x84d6b0c98b51529282289a294824418820c2),(115,p 0xd6b4c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step30842 : Forces 17 181 12 [1,6,0,0,11,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10005 [(145,p 0x8506b10a0b519312832a9462913c618830c2),(145,p 0x8506b109eb51931282ea92629134618830c2),(145,p 0x8506b0e9ab51931282aa90628f34618830c2),(435,p 0x8506b0d98b5192d282a890628d2c518828c2),(434,p 0x3c631818c6)] ?_
  decide +kernel

theorem step56186 : Forces 17 181 13 [1,6,0,0,0,11,0,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step92902 : Forces 17 181 15 [1,6,12,0,0,11,0,8,0,4,0,9,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92903 : Forces 17 181 15 [1,6,12,14,0,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step148562 : Forces 17 181 17 [1,6,12,0,14,11,0,8,0,4,0,9,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step148563 : Forces 17 181 17 [1,6,12,16,14,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9995 [(312,p 0x2141ac3a6ad464c4a0a94730839439c8),(313,p 0x2141ac3a6ad464b4a0a92730839439c8),(312,p 0x2141ac366ad464b4a0a92730839439c8)] ?_
  decide +kernel

theorem step169847 : Forces 17 181 18 [1,6,12,0,14,11,16,8,0,4,0,9,0,10,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step169848 : Forces 17 181 18 [1,6,12,17,14,11,16,8,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step169849 : Forces 17 181 18 [1,6,12,0,14,11,16,8,17,4,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step169850 : Forces 17 181 18 [1,6,12,0,14,11,16,8,0,4,17,9,0,10,3,2] [] Required := by
  refine priced 10007 [(556,p 0x8506b0835641aa3262502d2714930949488e41862083102),(1111,p 0x1ad68a4a42108)] ?_
  decide +kernel

theorem step169851 : Forces 17 181 18 [1,6,12,0,14,11,16,8,0,4,0,9,17,10,3,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step148564 : Forces 17 181 17 [1,6,12,0,14,11,16,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169849⟩, True.intro⟩, step169850⟩, True.intro⟩, step169851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148565 : Forces 17 181 17 [1,6,12,0,14,11,0,8,16,4,0,9,0,10,3,2] [] Required := by
  refine priced 115 [(2,p 0x10a0d621416a1ab48c5a0b94730a39478c41862083102),(4,p 0x10a0d61b356a18b48c5a0a94730839478c41862083102),(4,p 0x10a0d61b356a18b48b5a0a94730839468a41852082902),(1,p 0x35ad325ad44473982108)] ?_
  decide +kernel

theorem step148566 : Forces 17 181 17 [1,6,12,0,14,11,0,8,0,4,16,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step148567 : Forces 17 181 17 [1,6,12,0,14,11,0,8,0,4,0,9,16,10,3,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step117425 : Forces 17 181 16 [1,6,12,0,14,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step148562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148563⟩, True.intro⟩, True.intro⟩, step148564⟩, True.intro⟩, step148565⟩, True.intro⟩, step148566⟩, True.intro⟩, step148567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92904 : Forces 17 181 15 [1,6,12,0,14,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117425
  decide +kernel

theorem step148568 : Forces 17 181 17 [1,6,12,0,0,11,14,8,0,4,0,9,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148569 : Forces 17 181 17 [1,6,12,16,0,11,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281a2948),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step169852 : Forces 17 181 18 [1,6,12,0,16,11,14,8,0,4,0,9,0,10,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step169853 : Forces 17 181 18 [1,6,12,17,16,11,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step169854 : Forces 17 181 18 [1,6,12,0,16,11,14,8,17,4,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step169855 : Forces 17 181 18 [1,6,12,0,16,11,14,8,0,4,17,9,0,10,3,2] [] Required := by
  refine priced 10007 [(556,p 0x8506b0835641aa3262502d2714930949488e41862083102),(1111,p 0x1ad68a4a42108)] ?_
  decide +kernel

theorem step169856 : Forces 17 181 18 [1,6,12,0,16,11,14,8,0,4,0,9,17,10,3,2] [] Required := by
  refine collision 4 6 12 14 27 ?_
  decide +kernel

theorem step148570 : Forces 17 181 17 [1,6,12,0,16,11,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step169852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169854⟩, True.intro⟩, step169855⟩, True.intro⟩, step169856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148571 : Forces 17 181 17 [1,6,12,0,0,11,14,8,16,4,0,9,0,10,3,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a862d22d682278c41852082902),(769,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step148572 : Forces 17 181 17 [1,6,12,0,0,11,14,8,0,4,16,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step148573 : Forces 17 181 17 [1,6,12,0,0,11,14,8,0,4,0,9,16,10,3,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step117426 : Forces 17 181 16 [1,6,12,0,0,11,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step148568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148569⟩, step148570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148571⟩, True.intro⟩, step148572⟩, True.intro⟩, step148573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92905 : Forces 17 181 15 [1,6,12,0,0,11,14,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117426
  decide +kernel

theorem step92906 : Forces 17 181 15 [1,6,12,0,0,11,0,8,14,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step92907 : Forces 17 181 15 [1,6,12,0,0,11,0,8,0,4,14,9,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step92908 : Forces 17 181 15 [1,6,12,0,0,11,0,8,0,4,0,9,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73426 : Forces 17 181 14 [1,6,12,0,0,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step92902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92903⟩, step92904⟩, True.intro⟩, step92905⟩, True.intro⟩, step92906⟩, True.intro⟩, step92907⟩, True.intro⟩, step92908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56187 : Forces 17 181 13 [1,6,12,0,0,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73426
  decide +kernel

theorem step56188 : Forces 17 181 13 [1,6,0,12,0,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(175,p 0x4283588505a8c98941728e62641483c618830c2),(176,p 0x42835884d5a8c98941728e622394834618830c2),(351,p 0x4283586cd5a8c96941528e622394834518828c2),(263,p 0x426b5864c5a8a94941120e61a294824418820c2),(88,p 0x6b5a64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step56189 : Forces 17 181 13 [1,6,0,0,12,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56190 : Forces 17 181 13 [1,6,0,0,0,11,12,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(155,p 0x4283588505a8c98940c49c5a4c5513c618830c2),(155,p 0x4283588505a8c98940b49c524c4d13c618830c2),(310,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(78,p 0x4283586cd5a8c96940a49c524c44f2c518828c2),(232,p 0x109ad619316a2a525034b24418820c2),(775,p 0x18c6)] ?_
  decide +kernel

theorem step56191 : Forces 17 181 13 [1,6,0,0,0,11,0,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(411,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52,p 0x42835874d5a862d231682a51cc44f34618830c2),(51,p 0x4283586cd5a862d231682a51cc44f34618830c2),(52,p 0x4283586cd5a862d22d682a49cc44f34518828c2),(308,p 0x42835864c5a862d22d682a49cc3cd2c418820c2),(51,p 0x2139ac3262d42d692641cc34d24418820c2),(283,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step56192 : Forces 17 181 13 [1,6,0,0,0,11,0,8,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10007 [(541,p 0x42835841ab20d51b31282e59cc45134618830c2),(540,p 0x1ad69525282239cc34924318818c2),(270,p 0x1ad6894a439ce2c91c318818c2),(541,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step56193 : Forces 17 181 13 [1,6,0,0,0,11,0,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30843 : Forces 17 181 12 [1,6,0,0,0,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step56186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56187⟩, step56188⟩, step56189⟩, True.intro⟩, step56190⟩, True.intro⟩, step56191⟩, True.intro⟩, step56192⟩, True.intro⟩, step56193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56194 : Forces 17 181 13 [1,6,0,0,0,0,11,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step56195 : Forces 17 181 13 [1,6,12,0,0,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step56196 : Forces 17 181 13 [1,6,0,12,0,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(74,p 0x4283588505a8c98940b49caa241483c618830c2),(74,p 0x4283588505a8c98940b49caa2414834618830c2),(74,p 0x42835884f5a8c98940b49caa2414834618830c2),(259,p 0x4283586cd5a8c96940a49caa2394834518828c2),(260,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(37,p 0x4283586cc5a8c96940a49c8a239482c518828c2),(333,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step56197 : Forces 17 181 13 [1,6,0,0,12,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9997 [(98,p 0x4283588505a8c98940c49ca94629144718838c2),(196,p 0x4283588505a8c98940c49ca9462913c618830c2),(588,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(589,p 0x631818c6)] ?_
  decide +kernel

theorem step56198 : Forces 17 181 13 [1,6,0,0,0,12,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(155,p 0x4283588505a8c98940c49c5a4c5513c618830c2),(155,p 0x4283588505a8c98940b49c524c4d13c618830c2),(310,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(78,p 0x4283586cd5a8c96940a49c524c44f2c518828c2),(232,p 0x109ad619316a2a525034b24418820c2),(775,p 0x18c6)] ?_
  decide +kernel

theorem step56199 : Forces 17 181 13 [1,6,0,0,0,0,11,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 9996 [(102,p 0x42835884f5a862d2316816b3954d13c618830c2),(204,p 0x42835884d5a862d2316816b3954cf34618830c2),(170,p 0x42835884d5a862d2316816b39544f34618830c2),(102,p 0x2141ac366ad42d6916b41344d34518828c2),(136,p 0x2141ac3662d42d6916b41344d2c518828c2),(68,p 0x109ad619316a16b4913cb24418820c2),(102,p 0x84d6b0c98b5113cb24418820c2),(68,p 0x84d6b0c98b51134b24418820c2),(170,p 0xd6b4b96b50d2c91c318818c2)] ?_
  decide +kernel

theorem step56200 : Forces 17 181 13 [1,6,0,0,0,0,11,8,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10003 [(47,p 0x42835841ab20d51f31281893975513c718838c2),(93,p 0x42835841ab20d51931281893954d13c718838c2),(140,p 0x42835841ab1ad5192d2816939544f34518828c2),(327,p 0x42835839ab1ad5192d2814939344f34518828c2),(141,p 0x42835839ab1ad5192d2814939344f2c518828c2),(654,p 0x35ad14948f2c91c318818c2)] ?_
  decide +kernel

theorem step56201 : Forces 17 181 13 [1,6,0,0,0,0,11,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step30844 : Forces 17 181 12 [1,6,0,0,0,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step56194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56195⟩, step56196⟩, step56197⟩, step56198⟩, True.intro⟩, True.intro⟩, step56199⟩, True.intro⟩, step56200⟩, True.intro⟩, step56201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30845 : Forces 17 181 12 [1,6,0,0,0,0,0,8,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step30846 : Forces 17 181 12 [1,6,0,0,0,0,0,8,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step30847 : Forces 17 181 12 [1,6,0,0,0,0,0,8,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step13563 : Forces 17 181 11 [1,6,0,0,0,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step30839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30840⟩, step30841⟩, step30842⟩, step30843⟩, step30844⟩, True.intro⟩, step30845⟩, True.intro⟩, step30846⟩, True.intro⟩, step30847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4751 : Forces 17 181 10 [1,6,0,0,0,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step13554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13555⟩, step13556⟩, step13557⟩, step13558⟩, step13559⟩, True.intro⟩, step13560⟩, True.intro⟩, step13561⟩, True.intro⟩, step13562⟩, step13563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4752 : Forces 17 181 10 [1,6,0,0,0,0,0,8,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(128,p 0x42839a861416a3662505d74d13c618830c2),(96,p 0x42839a861356a3262505d54cf34618830c2),(97,p 0x42839a85b356a2e5a5055544f34518828c2),(352,p 0x42839a85b356a2e5a5055344d2c518828c2),(128,p 0x42839a85b356a2e5a5055144d2c518828c2),(289,p 0x42839a6d9316a2e52504513cb24418820c2),(160,p 0x16b58631818c6)] ?_
  decide +kernel

end Pure17L181
