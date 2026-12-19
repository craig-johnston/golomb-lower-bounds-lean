import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13484 : Forces 17 181 11 [1,6,0,0,0,8,0,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32cae51cc4cf34618830c2),(4,p 0x430a0d621356a32bae51cc44f34618830c2),(12,p 0x430a0d61d356a32baa49cc44f34518828c2),(8,p 0x4309ad619316a2eaa641cc3cb24418820c2),(4,p 0x109ad6992d6a2a8a239cc3491c318818c2),(2,p 0x109ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step30695 : Forces 17 181 12 [1,6,10,0,0,8,0,0,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e62678c41862083102),(4,p 0x218506b109ab5195d728e62278c41862083102),(12,p 0x218506b0e9ab5195d524e62278c41852082902),(8,p 0x2184d6b0c98b51755320e61e58841842082102),(4,p 0x84d6b4c96b5154511ce61a2108),(2,p 0x84d6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step30696 : Forces 17 181 12 [1,6,10,11,0,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step30697 : Forces 17 181 12 [1,6,10,0,11,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10007 [(296,p 0x10c283588505a8db2b94730a39488e41872083902),(85,p 0x10c283588505a8db2a94730839478c41862083102),(42,p 0x10c2835874d5a8caea94730839478c41862083102),(211,p 0x10c283586cd5a8caea94730839478c41862083102),(43,p 0x10c283586cd5a8caea92730839478c41852082902),(105,p 0x2135ad16b59544739c2108),(317,p 0x109ad68b5acaa239ce),(106,p 0x109ad68b5ac9a239ce)] ?_
  decide +kernel

theorem step56048 : Forces 17 181 13 [1,6,10,0,0,8,11,0,0,4,0,9,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step56049 : Forces 17 181 13 [1,6,10,12,0,8,11,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(68,p 0x86141ac4282d46d9310716831120a40e51872883942),(440,p 0x86141ac3a6ad465729071483111ca40c51852882942),(102,p 0x86141ac3a6ad465729071283111ca40c51852882942),(170,p 0x86141ac366ad4657290712830f1ca40c51852882942),(169,p 0x10c26b5864c5a8aaa420e21061a2948),(339,p 0x84d6b4c96b51544841c314a)] ?_
  decide +kernel

theorem step56050 : Forces 17 181 13 [1,6,10,0,12,8,11,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10005 [(189,p 0x86141ac4282d46d9310716830a41488e41872083902),(188,p 0x86141ac3a6ad4657290714830841478c41852082902),(189,p 0x86141ac3a6ad4657290712830841478c41852082902),(189,p 0x86141ac366ad4657290712830841478c41852082902),(188,p 0x216cd6b0b96b51544841c2108),(378,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step56051 : Forces 17 181 13 [1,6,10,0,0,8,11,12,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(257,p 0x86141ac366ad464b4a0524e29262268c41852082902),(598,p 0x2184d6b0c98b51529281e58841842082102),(86,p 0x2135ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step56052 : Forces 17 181 13 [1,6,10,0,0,8,11,0,12,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56053 : Forces 17 181 13 [1,6,10,0,0,8,11,0,0,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step56054 : Forces 17 181 13 [1,6,10,0,0,8,11,0,0,4,0,9,12,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x85073483988505a8db25a0e29062278e41862083102),(1,p 0x85073483986cd5a8cae520e29062278c41852082902),(1,p 0x85073483986cd5a8caa520e29062268c41852082902),(1,p 0x85073483986cd5a8baa520e21062268a41842082102)] ?_
  decide +kernel

theorem step56055 : Forces 17 181 13 [1,6,10,0,0,8,11,0,0,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30698 : Forces 17 181 12 [1,6,10,0,0,8,11,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step56048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56049⟩, step56050⟩, True.intro⟩, True.intro⟩, step56051⟩, step56052⟩, True.intro⟩, step56053⟩, True.intro⟩, step56054⟩, step56055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56056 : Forces 17 181 13 [1,6,10,0,0,8,0,11,0,4,0,9,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56057 : Forces 17 181 13 [1,6,10,12,0,8,0,11,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 51 [(1,p 0x86141ac426ad464c4a0b9473111ca40c51862883142),(1,p 0x86141ac426ad464b4a0b9473111ca40c51862883142),(1,p 0x86141ac366ad464b4a0a9473111ca40c51862883142),(3,p 0x10c26b5864c5a8b94941120e61a3148)] ?_
  decide +kernel

theorem step56058 : Forces 17 181 13 [1,6,10,0,12,8,0,11,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(299,p 0x86141ac4282d46cc4a0b94730a39488e41862083102),(149,p 0x86141ac366ad464b4a0a94730839478c41862083102),(149,p 0x86141ac366ad464b4a0a92730839478c41862083102),(149,p 0x86141ac366ad464b4a0a92730839468c41852082902),(150,p 0x426b5a5cb5a852524473982108),(298,p 0x2135ad16b5894a439ce)] ?_
  decide +kernel

theorem step56059 : Forces 17 181 13 [1,6,10,0,0,8,12,11,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(257,p 0x86141ac366ad464b4a0524e29262268c41852082902),(598,p 0x2184d6b0c98b51529281e58841842082102),(86,p 0x2135ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step56060 : Forces 17 181 13 [1,6,10,0,0,8,0,11,12,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step56061 : Forces 17 181 13 [1,6,10,0,0,8,0,11,0,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step56062 : Forces 17 181 13 [1,6,10,0,0,8,0,11,0,4,0,9,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56063 : Forces 17 181 13 [1,6,10,0,0,8,0,11,0,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step30699 : Forces 17 181 12 [1,6,10,0,0,8,0,11,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step56056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56057⟩, step56058⟩, True.intro⟩, step56059⟩, True.intro⟩, step56060⟩, True.intro⟩, step56061⟩, True.intro⟩, step56062⟩, step56063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30700 : Forces 17 181 12 [1,6,10,0,0,8,0,0,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(122,p 0x10c283588505a872d26592ce62a88e41872083902),(135,p 0x10c2835884e5a86ad265528e62278e41862083102),(6,p 0x10c283586cd5a862d25d528e62278c41862083102),(39,p 0x10c283586cd5a862d25d528e62278c41852082902),(436,p 0x10c283586cd5a862d25d528e62268c41852082902),(7,p 0x10c283586cd5a862d25d528e61e68c41852082902),(38,p 0x10c283586cd5a862d255524e61e68c41852082902),(199,p 0x84d6b4b96b5113c73985922106),(321,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step30701 : Forces 17 181 12 [1,6,10,0,0,8,0,0,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 9999 [(122,p 0x10c2835841ab20d51b6592ce62278e41862083102),(569,p 0x10c2835841ab1ad5195d728e62278c41862083102),(81,p 0x42d9ad6195511ce61a48841842082102),(366,p 0x109ad6954511ce61a2108)] ?_
  decide +kernel

theorem step30702 : Forces 17 181 12 [1,6,10,0,0,8,0,0,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10002 [(56,p 0x10a0e6907310a0b51b65728e62278e41862083102),(154,p 0x10a0e690730e9ab5195d528e62278c41852082902),(547,p 0x10a0e690730e9ab5195d524e62278c41852082902),(155,p 0x10a0e690730d9ab5195d524e62268a41842082102),(84,p 0x10a0e690730d9ab51755320e61e58841842082102)] ?_
  decide +kernel

theorem step30703 : Forces 17 181 12 [1,6,10,0,0,8,0,0,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step13485 : Forces 17 181 11 [1,6,10,0,0,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step30695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30696⟩, step30697⟩, True.intro⟩, step30698⟩, step30699⟩, step30700⟩, True.intro⟩, step30701⟩, True.intro⟩, step30702⟩, step30703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13486 : Forces 17 181 11 [1,6,0,10,0,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(161,p 0x218506b10a0b51b6592ce62641483c718838c2),(54,p 0x218506b109eb51965728e62241483c618830c2),(54,p 0x218506b0d9ab51965528e622394834618830c2),(215,p 0x218506b0d9ab5195d528e622394834518828c2),(54,p 0x218506b0d9ab5195d528e61e394834518828c2),(268,p 0x2184e6b0c98b51755120e61e314824418820c2),(54,p 0x2184d6b0c98b51755120e61e314824418820c2),(269,p 0x2184d6b0c98b51755120e61a314824418820c2)] ?_
  decide +kernel

theorem step13487 : Forces 17 181 11 [1,6,0,0,10,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(102,p 0x218506b10a0b51b65728e61472913c718838c2),(58,p 0x218506b10a0b51b65728e61472913c618830c2),(58,p 0x218506b10a0b51965728e614728f34618830c2),(146,p 0x218506b109ab51965728e614728f34618830c2),(146,p 0x218506b0e9ab5195d528e612728f34618830c2),(218,p 0x218506b0e9ab5195d524e610728f34518828c2),(445,p 0x426b5a2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step13488 : Forces 17 181 11 [1,6,0,0,0,8,10,0,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(179,p 0x218506b10a0b51b64c41c5a0c5513c718838c2),(89,p 0x218506b10a0b51b64b41c520c4d13c718838c2),(251,p 0x218506b0d9ab5195ca41c520c44f34518828c2),(101,p 0x218506b0d98b51954a41c420c3cd2c418820c2),(24,p 0x218506b0c98b51754941c420c3cd24418820c2),(322,p 0x2184d6b0c98b51554841c420c3cb24418820c2),(221,p 0x109ad6972d6a2a42102c91c318818c2)] ?_
  decide +kernel

theorem step30704 : Forces 17 181 12 [1,6,0,0,0,8,0,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step56064 : Forces 17 181 13 [1,6,11,0,0,8,0,10,0,4,0,9,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56065 : Forces 17 181 13 [1,6,11,12,0,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x10ba6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step56066 : Forces 17 181 13 [1,6,11,0,12,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(299,p 0x86141ac4282d46cc4a0b94730a39488e41862083102),(149,p 0x86141ac366ad464b4a0a94730839478c41862083102),(149,p 0x86141ac366ad464b4a0a92730839478c41862083102),(149,p 0x86141ac366ad464b4a0a92730839468c41852082902),(150,p 0x426b5a5cb5a852524473982108),(298,p 0x2135ad16b5894a439ce)] ?_
  decide +kernel

theorem step56067 : Forces 17 181 13 [1,6,11,0,0,8,12,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(257,p 0x86141ac366ad464b4a0524e29262268c41852082902),(598,p 0x2184d6b0c98b51529281e58841842082102),(86,p 0x2135ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step56068 : Forces 17 181 13 [1,6,11,0,0,8,0,10,12,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x86141ac366ad4316916b41528e62268c41852082902),(477,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step56069 : Forces 17 181 13 [1,6,11,0,0,8,0,10,0,4,12,9,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x2135ad1294911ce6162108)] ?_
  decide +kernel

theorem step56070 : Forces 17 181 13 [1,6,11,0,0,8,0,10,0,4,0,9,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56071 : Forces 17 181 13 [1,6,11,0,0,8,0,10,0,4,0,9,0,12,3,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step30705 : Forces 17 181 12 [1,6,11,0,0,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step56064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56065⟩, step56066⟩, True.intro⟩, step56067⟩, True.intro⟩, step56068⟩, True.intro⟩, step56069⟩, True.intro⟩, step56070⟩, step56071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30706 : Forces 17 181 12 [1,6,0,11,0,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(59,p 0x10c2835884f5a8c98941728e62241483c618830c2),(137,p 0x10c2835884f5a8c98941728e622414834618830c2),(58,p 0x10c2835874d5a8c98941728e622414834618830c2),(196,p 0x10c2835874d5a8c98941528e622394834518828c2),(39,p 0x10c283586cd5a8c98941528e622394834518828c2),(255,p 0x10c283586cd5a8c96941524e622394834518828c2),(332,p 0x10be6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step30707 : Forces 17 181 12 [1,6,0,0,11,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(273,p 0x10c283588505a8d98941728e614729134618830c2),(454,p 0x10c2835874d5a8c96941528e610728f34618830c2),(273,p 0x84d6b4b96b50a4a488e73091c318818c2),(91,p 0x109ad6894a439ce1c318818c2),(182,p 0xe73818c6)] ?_
  decide +kernel

theorem step30708 : Forces 17 181 12 [1,6,0,0,0,8,11,10,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 4999 [(169,p 0x10c283588505a8d98940c49c5a4c55144718838c2),(19,p 0x10c283586cd5a8c96940a49c524c44d2c418820c2),(19,p 0x10c2835864c5a8b94940a49c4a4c44d2c418820c2),(94,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(150,p 0x86135ac3262d454a4a04a4e3cb24418820c2),(94,p 0x4309ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step30709 : Forces 17 181 12 [1,6,0,0,0,8,0,10,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(162,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(65,p 0x10c283586cd5a862d231682a51cc44f34618830c2),(130,p 0x10c283586cd5a862d231682a51cc44d34518828c2),(421,p 0x10c283586cd5a862d231682a51cc3cd34518828c2),(65,p 0x10c283586cc5a862d231682a51cc3cd34518828c2),(129,p 0x86141ac3262d42d692a51cc3cd24418820c2),(114,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30710 : Forces 17 181 12 [1,6,0,0,0,8,0,10,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 10002 [(227,p 0x10c2835841ab20d51b31283259cc4d13c618830c2),(228,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(227,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(227,p 0x426b5a29292239cc3491c318818c2),(455,p 0x39ce1218c6)] ?_
  decide +kernel

theorem step30711 : Forces 17 181 12 [1,6,0,0,0,8,0,10,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(231,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(19,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(501,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(20,p 0x10a0e690730d9ab51729282a49cc44d24418820c2),(135,p 0x10a0e690730d9ab51729282641cc3cb24418820c2),(19,p 0x10a0e690730c98b51729282641cc3cb24418820c2),(77,p 0x850734c98b51729282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step56072 : Forces 17 181 13 [1,6,0,0,0,8,0,10,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step73384 : Forces 17 181 14 [1,6,12,0,0,8,0,10,0,4,0,9,0,11,3,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73385 : Forces 17 181 14 [1,6,12,13,0,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10000 [(112,p 0x2141ac427ad464c4a0b94731120a40e51862883142),(337,p 0x2141ac3a6ad464c4a0a9473111ca40c51862883142),(113,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(674,p 0x426b5864c5a8b94941120e61a3148)] ?_
  decide +kernel

theorem step73386 : Forces 17 181 14 [1,6,12,0,13,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10001 [(370,p 0x2141ac4282d46cc4a0b94730a39488e41862083102),(257,p 0x2141ac366ad464b4a0a94730839478c41862083102),(85,p 0x2141ac366ad464b4a0a94730839468c41852082902),(29,p 0x2141ac3262d45ca4a0a90730839468a41842082102),(57,p 0x6b5a5cb5a852524473982108)] ?_
  decide +kernel

theorem step117395 : Forces 17 181 16 [1,6,12,0,0,8,13,10,0,4,0,9,0,11,3,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step117396 : Forces 17 181 16 [1,6,12,15,0,8,13,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 9997 [(53,p 0x10a0d621416a366250312716931520a41051872883942),(214,p 0x10a0d6213d6a3262502d2714931120a40e51862883142),(375,p 0x10a0d61b356a325a5029271493111ca40c51852882942),(534,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step117397 : Forces 17 181 16 [1,6,12,0,15,8,13,10,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step117398 : Forces 17 181 16 [1,6,12,0,0,8,13,10,15,4,0,9,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117399 : Forces 17 181 16 [1,6,12,0,0,8,13,10,0,4,15,9,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step117400 : Forces 17 181 16 [1,6,12,0,0,8,13,10,0,4,0,9,15,11,3,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step92863 : Forces 17 181 15 [1,6,12,0,0,8,13,10,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117396⟩, step117397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117398⟩, True.intro⟩, step117399⟩, True.intro⟩, step117400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73387 : Forces 17 181 14 [1,6,12,0,0,8,13,10,0,4,0,9,0,11,3,2] [] Required := by
  refine advance 13 15 ?_ step92863
  decide +kernel

theorem step73388 : Forces 17 181 14 [1,6,12,0,0,8,0,10,13,4,0,9,0,11,3,2] [] Required := by
  refine priced 5000 [(184,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(184,p 0x2141ac366ad4316916b41528e62268c41852082902),(92,p 0x2141ac3662d4316916b41524e61e68a41842082102),(31,p 0x84d6b0c98b51120e61a58841842082102),(153,p 0xd6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step73389 : Forces 17 181 14 [1,6,12,0,0,8,0,10,0,4,13,9,0,11,3,2] [] Required := by
  refine priced 10003 [(363,p 0x2141ac20d5906a8c9894172ce62688e41862083102),(259,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(155,p 0x84d6b0b94941120e61a58841842082102),(52,p 0x35ad2a4a504483986922106)] ?_
  decide +kernel

theorem step73390 : Forces 17 181 14 [1,6,12,0,0,8,0,10,0,4,0,9,13,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56073 : Forces 17 181 13 [1,6,12,0,0,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step73384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73385⟩, step73386⟩, True.intro⟩, step73387⟩, True.intro⟩, step73388⟩, True.intro⟩, step73389⟩, True.intro⟩, step73390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56074 : Forces 17 181 13 [1,6,0,12,0,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10003 [(175,p 0x4283588505a8c98941728e62641483c618830c2),(176,p 0x42835884d5a8c98941728e622394834618830c2),(351,p 0x4283586cd5a8c96941528e622394834518828c2),(263,p 0x426b5864c5a8a94941120e61a294824418820c2),(88,p 0x6b5a64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step56075 : Forces 17 181 13 [1,6,0,0,12,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56076 : Forces 17 181 13 [1,6,0,0,0,8,12,10,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10004 [(302,p 0x4283588505a8d98940c49c5a4c55144718838c2),(116,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(46,p 0x2141ac3262d45ca4a0524e44d24418820c2),(278,p 0x2139ac3262d45ca4a04a4e3cb24418820c2),(47,p 0x109cd619316a2a52503cb24418820c2),(278,p 0x109ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step56077 : Forces 17 181 13 [1,6,0,0,0,8,0,10,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 8 10 13 16 16 ?_
  decide +kernel

theorem step56078 : Forces 17 181 13 [1,6,0,0,0,8,0,10,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

theorem step56079 : Forces 17 181 13 [1,6,0,0,0,8,0,10,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30712 : Forces 17 181 12 [1,6,0,0,0,8,0,10,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step56072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56073⟩, step56074⟩, step56075⟩, True.intro⟩, step56076⟩, True.intro⟩, step56077⟩, True.intro⟩, step56078⟩, True.intro⟩, step56079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13489 : Forces 17 181 11 [1,6,0,0,0,8,0,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step30704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30705⟩, step30706⟩, step30707⟩, True.intro⟩, step30708⟩, True.intro⟩, step30709⟩, True.intro⟩, step30710⟩, True.intro⟩, step30711⟩, step30712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13490 : Forces 17 181 11 [1,6,0,0,0,8,0,0,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(168,p 0x218506b10a0b50d5a4cae51cc44f34618830c2),(672,p 0x218506b0d9ab50c5a4baa51cc44f34518828c2),(168,p 0x426b5a64b5a889e39cc2c91c318818c2),(168,p 0x109ad6972d6a2239ce2c91c318818c2),(85,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step13491 : Forces 17 181 11 [1,6,0,0,0,8,0,0,0,4,10,9,0,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0x218506b0835641aa36cb259cc4d13c618830c2),(222,p 0x218506b0835635aa32cae51cc44f34618830c2),(223,p 0x218506b0835635aa32bae51cc44f34618830c2),(222,p 0x2135ad2a8a239cc3491c318818c2),(222,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step13492 : Forces 17 181 11 [1,6,0,0,0,8,0,0,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 9999 [(30,p 0x2141cd20e621416a36db259cc5513c618830c2),(25,p 0x2141cd20e621416a36cae51cc54f34518828c2),(100,p 0x2141cd20e61d356a32baa51cc44f34518828c2),(677,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(56,p 0x2141cd20e61b356a32aaa49cc44b24418820c2),(45,p 0x2141cd20e61b356a2eaaa49cc44b24418820c2),(55,p 0x2141cd20e61b356a2eaa241cc34924418820c2)] ?_
  decide +kernel

theorem step30713 : Forces 17 181 12 [1,6,0,0,0,8,0,0,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step56080 : Forces 17 181 13 [1,6,11,0,0,8,0,0,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e62678c41862083102),(4,p 0x8506b109ab5195d728e62278c41862083102),(12,p 0x8506b0e9ab5195d524e62278c41852082902),(8,p 0x84d6b0c98b51755320e61e58841842082102),(4,p 0xd6b4c96b5154511ce61a2108),(2,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step56081 : Forces 17 181 13 [1,6,11,12,0,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9999 [(141,p 0x42835884e5a8cb2a9473111ca40e51862883142),(422,p 0x42835874d5a8caea9473111ca40c51862883142),(564,p 0x84d6b0c98b51555120e61a2948),(141,p 0x35ad325ad4551447398314a),(422,p 0x35ad2e5ad45513c7398294a),(141,p 0xb96b51544739c294a)] ?_
  decide +kernel

theorem step56082 : Forces 17 181 13 [1,6,11,0,12,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59344739c2108)] ?_
  decide +kernel

theorem step56083 : Forces 17 181 13 [1,6,11,0,0,8,12,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step92864 : Forces 17 181 15 [1,6,11,0,0,8,0,12,0,4,0,9,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92865 : Forces 17 181 15 [1,6,11,14,0,8,0,12,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac3e6ad464c4a0a9473111ca40c51862883142),(1282,p 0x426b5864c5a8a94941120e61a3148),(513,p 0x6b5a64b5a8a92941120e61a2948),(257,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step92866 : Forces 17 181 15 [1,6,11,0,14,8,0,12,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(254,p 0x2141ac4282d46cc4a0b94730a39488e41862083102),(339,p 0x2141ac3a6ad464b4a0a94730839478c41862083102),(170,p 0x2141ac3262d45ca4a0990730739468a41842082102),(593,p 0x6b5a5cb5a852523c73982108)] ?_
  decide +kernel

theorem step92867 : Forces 17 181 15 [1,6,11,0,0,8,14,12,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x84d6b0c98b51529281e58841842082102),(1666,p 0x35ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step92868 : Forces 17 181 15 [1,6,11,0,0,8,0,12,14,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step92869 : Forces 17 181 15 [1,6,11,0,0,8,0,12,0,4,14,9,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step92870 : Forces 17 181 15 [1,6,11,0,0,8,0,12,0,4,0,9,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73391 : Forces 17 181 14 [1,6,11,0,0,8,0,12,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step92864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92865⟩, step92866⟩, True.intro⟩, step92867⟩, True.intro⟩, step92868⟩, True.intro⟩, step92869⟩, True.intro⟩, step92870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56084 : Forces 17 181 13 [1,6,11,0,0,8,0,12,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73391
  decide +kernel

theorem step56085 : Forces 17 181 13 [1,6,11,0,0,8,0,0,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step56086 : Forces 17 181 13 [1,6,11,0,0,8,0,0,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4d11ce7162108)] ?_
  decide +kernel

theorem step56087 : Forces 17 181 13 [1,6,11,0,0,8,0,0,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e62678c41862083102),(4,p 0x109ab5195d728e62278c41862083102),(12,p 0xe9ab5195d524e62278c41852082902),(8,p 0xc98b51755320e61e58841842082102),(4,p 0xc96b5154511ce61a2108),(2,p 0x5ad64d11ce7162108)] ?_
  decide +kernel

theorem step30714 : Forces 17 181 12 [1,6,11,0,0,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step56080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56081⟩, step56082⟩, True.intro⟩, step56083⟩, step56084⟩, step56085⟩, True.intro⟩, step56086⟩, True.intro⟩, step56087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30715 : Forces 17 181 12 [1,6,0,11,0,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(91,p 0x8506b10a0b51b6592ce62641483c718838c2),(120,p 0x8506b10a0b51965728e62241483c618830c2),(242,p 0x8506b0d9ab5195d528e622394834518828c2),(121,p 0x8506b0d9ab5195d528e61e394834518828c2),(30,p 0x84e6b0c98b51755320e61e314824418820c2),(363,p 0x84d6b0c98b51755120e61e314824418820c2),(181,p 0x84d6b0c98b51755120e61a314824418820c2)] ?_
  decide +kernel

theorem step30716 : Forces 17 181 12 [1,6,0,0,11,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 28 [(1,p 0x8506b10a0b51b65728e61472913c618830c2),(1,p 0x8506b0d9ab5195d524e610728f34618830c2),(1,p 0x6b5a2d6b2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step30717 : Forces 17 181 12 [1,6,0,0,0,8,11,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 1000000 [(18622,p 0x8506b10a0b51b64c41c5a0c5513c718838c2),(9311,p 0x8506b10a0b51b64b41c520c4d13c718838c2),(22346,p 0x8506b0d9ab5195ca41c520c44f34518828c2),(1863,p 0x8506b0c98b51754941c420c3cd24418820c2),(18622,p 0x84f6b0c98b51754941c420c3cd24418820c2),(26070,p 0x84d6b0c98b51554841c420c3cb24418820c2),(26071,p 0x1ad6972d6a2a42102c91c318818c2)] ?_
  decide +kernel

theorem step56088 : Forces 17 181 13 [1,6,0,0,0,8,0,11,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step92871 : Forces 17 181 15 [1,6,12,0,0,8,0,11,0,4,0,9,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92872 : Forces 17 181 15 [1,6,12,14,0,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10002 [(345,p 0x2141ac4272d464c4a0a9473111ca40c51862883142),(345,p 0x2141ac366ad464c4a0a9473111ca40c51862883142),(344,p 0x426b5864c5a8b94941120e61a2948),(1035,p 0x39ce)] ?_
  decide +kernel

theorem step92873 : Forces 17 181 15 [1,6,12,0,14,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 204 [(7,p 0x2141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x2141ac3a6ad464c4a0a94730839478c41862083102),(4,p 0x2141ac366ad464b4a0a94730839468c41852082902),(1,p 0x2141ac3262d45ca4a0a90730839468a41842082102)] ?_
  decide +kernel

theorem step148520 : Forces 17 181 17 [1,6,12,0,0,8,14,11,0,4,0,9,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148521 : Forces 17 181 17 [1,6,12,16,0,8,14,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10004 [(233,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(1162,p 0x84d6b0c98b51529281e2948),(465,p 0x74d6b0c98b51529281a2948),(466,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step148522 : Forces 17 181 17 [1,6,12,0,16,8,14,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10004 [(110,p 0x10a0d621416a3262502d2714930949488e41862083102),(330,p 0x8506b0e9ab5192d2814938a49878c41862083102),(549,p 0x2139ac3262d454a4a058841842082102),(1319,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step148523 : Forces 17 181 17 [1,6,12,0,0,8,14,11,16,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step148524 : Forces 17 181 17 [1,6,12,0,0,8,14,11,0,4,16,9,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step148525 : Forces 17 181 17 [1,6,12,0,0,8,14,11,0,4,0,9,16,10,3,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step117401 : Forces 17 181 16 [1,6,12,0,0,8,14,11,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step148520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148521⟩, step148522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148523⟩, True.intro⟩, step148524⟩, True.intro⟩, step148525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92874 : Forces 17 181 15 [1,6,12,0,0,8,14,11,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117401
  decide +kernel

theorem step92875 : Forces 17 181 15 [1,6,12,0,0,8,0,11,14,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step92876 : Forces 17 181 15 [1,6,12,0,0,8,0,11,0,4,14,9,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step92877 : Forces 17 181 15 [1,6,12,0,0,8,0,11,0,4,0,9,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73392 : Forces 17 181 14 [1,6,12,0,0,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step92871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92872⟩, step92873⟩, True.intro⟩, step92874⟩, True.intro⟩, step92875⟩, True.intro⟩, step92876⟩, True.intro⟩, step92877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56089 : Forces 17 181 13 [1,6,12,0,0,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73392
  decide +kernel

theorem step56090 : Forces 17 181 13 [1,6,0,12,0,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(175,p 0x4283588505a8c98941728e62641483c618830c2),(176,p 0x42835884d5a8c98941728e622394834618830c2),(351,p 0x4283586cd5a8c96941528e622394834518828c2),(263,p 0x426b5864c5a8a94941120e61a294824418820c2),(88,p 0x6b5a64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step56091 : Forces 17 181 13 [1,6,0,0,12,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56092 : Forces 17 181 13 [1,6,0,0,0,8,12,11,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10005 [(340,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(185,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(277,p 0x2141ac3262d45ca4a04a4e3cd24418820c2),(31,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(371,p 0x1218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step56093 : Forces 17 181 13 [1,6,0,0,0,8,0,11,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(411,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52,p 0x42835874d5a862d231682a51cc44f34618830c2),(51,p 0x4283586cd5a862d231682a51cc44f34618830c2),(52,p 0x4283586cd5a862d22d682a49cc44f34518828c2),(308,p 0x42835864c5a862d22d682a49cc3cd2c418820c2),(51,p 0x2139ac3262d42d692641cc34d24418820c2),(283,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step56094 : Forces 17 181 13 [1,6,0,0,0,8,0,11,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10007 [(541,p 0x42835841ab20d51b31282e59cc45134618830c2),(540,p 0x1ad69525282239cc34924318818c2),(270,p 0x1ad6894a439ce2c91c318818c2),(541,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step56095 : Forces 17 181 13 [1,6,0,0,0,8,0,11,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30718 : Forces 17 181 12 [1,6,0,0,0,8,0,11,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step56088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56089⟩, step56090⟩, step56091⟩, True.intro⟩, step56092⟩, True.intro⟩, step56093⟩, True.intro⟩, step56094⟩, True.intro⟩, step56095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30719 : Forces 17 181 12 [1,6,0,0,0,8,0,0,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step30720 : Forces 17 181 12 [1,6,0,0,0,8,0,0,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step30721 : Forces 17 181 12 [1,6,0,0,0,8,0,0,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step13493 : Forces 17 181 11 [1,6,0,0,0,8,0,0,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step30713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30714⟩, step30715⟩, step30716⟩, True.intro⟩, step30717⟩, step30718⟩, step30719⟩, True.intro⟩, step30720⟩, True.intro⟩, step30721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4729 : Forces 17 181 10 [1,6,0,0,0,8,0,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step13484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13485⟩, step13486⟩, step13487⟩, True.intro⟩, step13488⟩, step13489⟩, step13490⟩, True.intro⟩, step13491⟩, True.intro⟩, step13492⟩, step13493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4730 : Forces 17 181 10 [1,6,0,0,0,8,0,0,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 588 [(1,p 0x42839a861416a36cae59cc5513c718838c2),(2,p 0x42839a861416a36cae51cc54f3c618830c2),(12,p 0x42839a861416a36cae51cc4cf3c618830c2),(2,p 0x42839a861416a36cae51cc4cf34618830c2),(5,p 0x42839a85b356a32baa51cc44f34618830c2),(16,p 0x42839a85b356a2ebaa51cc44f34518828c2),(2,p 0x42839a6d9316a2eaa641cc3cb24418820c2),(18,p 0x42839a6d9316a2eaa241cc3cb24418820c2),(4,p 0x42839a6d72d6a2a9a239cc34924318818c2)] ?_
  decide +kernel

end Pure17L181
