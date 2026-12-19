import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1851 : Forces 15 137 10 [1,3,0,0,0,5,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa49cc44f34518828c2),(2,p 0x3abaeaa641cc3cd24418820c2),(2,p 0x2eaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1852 : Forces 15 137 10 [1,3,9,0,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

theorem step1853 : Forces 15 137 10 [1,3,0,9,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 9997 [(119,p 0x1d75d5d528e626414834618830c2),(357,p 0x1d75b5d528e622394834618830c2),(595,p 0x1d65555320e61e314824418820c2),(119,p 0x1d5d555320e61e314824418820c2),(239,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step1854 : Forces 15 137 10 [1,3,0,0,9,5,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 9998 [(55,p 0x1d75d65528e61272913c618830c2),(440,p 0x1d75d65528e612729134618830c2),(54,p 0x1d75d5d528e612729134618830c2),(55,p 0x1d7595d324e610728f34618830c2),(220,p 0x1d5d54d120e60e728d24318818c2),(55,p 0xcaa9a678e730b1c318818c2),(550,p 0xbaa9a278e73091c318818c2)] ?_
  decide +kernel

theorem step3508 : Forces 15 137 11 [1,3,0,0,0,5,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595ca41c4a0c44f34518828c2),(2,p 0x1d5d754941c420c3cd24418820c2),(2,p 0xbaaaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step3509 : Forces 15 137 11 [1,3,10,0,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3510 : Forces 15 137 11 [1,3,0,10,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine priced 9997 [(222,p 0xebaeae520e29062641483c718838c2),(222,p 0xeb6baa4a0e25061e394824418820c2),(223,p 0xeb2aaa4a0e25061e394824418820c2),(666,p 0xeb2aaa4a0e21061e314824418820c2),(667,p 0x2a4a52)] ?_
  decide +kernel

theorem step3511 : Forces 15 137 11 [1,3,0,0,10,5,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step3512 : Forces 15 137 11 [1,3,0,0,0,5,9,10,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(247,p 0xebab94940a49c524c44f24418820c2),(494,p 0xeb6a94940949c4a4c44f24418820c2),(617,p 0x7595494a04a4e3cd24418820c2),(617,p 0x2eaaa4a503491c318818c2),(494,p 0x152529162108)] ?_
  decide +kernel

theorem step3513 : Forces 15 137 11 [1,3,0,0,0,5,9,0,10,0,0,7,6,2] [] Required := by
  refine priced 9999 [(357,p 0xeba72925ca41c520c4d13c618830c2),(714,p 0xeb25a9254941c4a0c3cd24418820c2),(358,p 0x1754a52442103491c318818c2)] ?_
  decide +kernel

theorem step3514 : Forces 15 137 11 [1,3,0,0,0,5,9,0,0,10,0,7,6,2] [] Required := by
  refine priced 9998 [(253,p 0xe9cb51d5ca41c520c4d134618830c2),(253,p 0xe9cb51954a41c4a0c44f2c418820c2),(633,p 0xe98b51554941c420c3cd24418820c2),(380,p 0x2d6b2a42103491c318818c2),(253,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step3515 : Forces 15 137 11 [1,3,0,0,0,5,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 9999 [(126,p 0x75d64a41c520c4d134618830c2),(314,p 0x75d5ca41c520c45134618830c2),(95,p 0x75554941c4a0c3cd24418820c2),(377,p 0x65554941c4a0c3cd24418820c2),(94,p 0x65554841c420c3cd24418820c2),(126,p 0x2aaa6420e3491c318818c2),(126,p 0xaaa42103491c318818c2),(189,p 0xaa642103491c318818c2)] ?_
  decide +kernel

theorem step1855 : Forces 15 137 10 [1,3,0,0,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3509⟩, step3510⟩, step3511⟩, True.intro⟩, True.intro⟩, step3512⟩, step3513⟩, step3514⟩, step3515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3516 : Forces 15 137 11 [1,3,0,0,0,5,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3517 : Forces 15 137 11 [1,3,10,0,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3518 : Forces 15 137 11 [1,3,0,10,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine priced 9996 [(185,p 0xebae98941528e626414834618830c2),(185,p 0xebac96941528e626414834618830c2),(741,p 0xeb2a94941320e61e314824418820c2),(185,p 0xeaea94941120e61a314824418820c2),(556,p 0x2a4a52)] ?_
  decide +kernel

theorem step3519 : Forces 15 137 11 [1,3,0,0,10,5,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step3520 : Forces 15 137 11 [1,3,0,0,0,5,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step3521 : Forces 15 137 11 [1,3,0,0,0,5,0,9,10,0,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0xeba729231482a51cc4d134618830c2),(741,p 0xeb2529229482641cc3cd24418820c2),(370,p 0x5d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8180 : Forces 15 137 12 [1,3,0,0,0,5,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8181 : Forces 15 137 12 [1,3,11,0,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8182 : Forces 15 137 12 [1,3,0,11,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(556,p 0x74c5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x64b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step8183 : Forces 15 137 12 [1,3,0,0,11,5,0,9,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(486,p 0x74e5a8e98941528e612729134618830c2),(70,p 0x74e5a8d96941528e612729134618830c2),(138,p 0x74d5a8a94941320e610728d24418820c2),(139,p 0x74c5a8a94941120e60e728d24418820c2),(556,p 0x16b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step8184 : Forces 15 137 12 [1,3,0,0,0,5,11,9,0,10,0,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step8185 : Forces 15 137 12 [1,3,0,0,0,5,0,9,11,10,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a872d231682a51cc4d134618830c2),(741,p 0x1d316a2641cc3cd24418820c2),(370,p 0x2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8186 : Forces 15 137 12 [1,3,0,0,0,5,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3522 : Forces 15 137 11 [1,3,0,0,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step8180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8181⟩, step8182⟩, step8183⟩, True.intro⟩, step8184⟩, True.intro⟩, step8185⟩, True.intro⟩, step8186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3523 : Forces 15 137 11 [1,3,0,0,0,5,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1856 : Forces 15 137 10 [1,3,0,0,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3517⟩, step3518⟩, step3519⟩, True.intro⟩, step3520⟩, True.intro⟩, step3521⟩, step3522⟩, step3523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3524 : Forces 15 137 11 [1,3,0,0,0,5,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3525 : Forces 15 137 11 [1,3,10,0,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step8187 : Forces 15 137 12 [1,3,0,10,0,5,0,0,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step8188 : Forces 15 137 12 [1,3,11,10,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8189 : Forces 15 137 12 [1,3,0,10,11,5,0,0,9,0,0,7,6,2] [] Required := by
  refine priced 9995 [(312,p 0x75d31492ea92730939441c834618830c2),(313,p 0x75d31492ea92730839439c834518828c2),(312,p 0x75d31492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step8190 : Forces 15 137 12 [1,3,0,10,0,5,11,0,9,0,0,7,6,2] [] Required := by
  refine priced 10003 [(323,p 0x75d39492e520e29062641483c618830c2),(483,p 0x7592d492a4a0e21061e314824418820c2),(484,p 0x75729492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8191 : Forces 15 137 12 [1,3,0,10,0,5,0,11,9,0,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x75d394918a41528e626414834618830c2),(741,p 0x759294914a41320e61e314824418820c2),(370,p 0xbaa52923c7398314a1c318818c2)] ?_
  decide +kernel

theorem step17211 : Forces 15 137 13 [1,3,0,10,0,5,0,0,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step17212 : Forces 15 137 13 [1,3,12,10,0,5,0,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17213 : Forces 15 137 13 [1,3,0,10,12,5,0,0,9,11,0,7,6,2] [] Required := by
  refine priced 10005 [(87,p 0x3a72d439692ea94730939449c83c618830c2),(609,p 0x3a72d439692ea92730939439c834618830c2),(174,p 0xe96b5154c839839ca2c418820c2),(87,p 0x2d6b2639ce24318818c2),(869,p 0x2239ce)] ?_
  decide +kernel

theorem step35217 : Forces 15 137 15 [1,3,0,10,0,5,12,0,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35218 : Forces 15 137 15 [1,3,14,10,0,5,12,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step35219 : Forces 15 137 15 [1,3,0,10,14,5,12,0,9,11,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step35220 : Forces 15 137 15 [1,3,0,10,0,5,12,14,9,11,0,7,6,2] [] Required := by
  refine priced 9997 [(333,p 0x74e5a872d22d6826414834618830c2),(334,p 0x3a62d42d691e314824418820c2),(666,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step35221 : Forces 15 137 15 [1,3,0,10,0,5,12,0,9,11,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28649 : Forces 15 137 14 [1,3,0,10,0,5,12,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step35217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35218⟩, True.intro⟩, step35219⟩, True.intro⟩, True.intro⟩, step35220⟩, True.intro⟩, True.intro⟩, step35221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17214 : Forces 15 137 13 [1,3,0,10,0,5,12,0,9,11,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28649
  decide +kernel

theorem step35222 : Forces 15 137 15 [1,3,0,10,0,5,0,12,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35223 : Forces 15 137 15 [1,3,14,10,0,5,0,12,9,11,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0xe96b51120e61e3148)] ?_
  decide +kernel

theorem step35224 : Forces 15 137 15 [1,3,0,10,14,5,0,12,9,11,0,7,6,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step35225 : Forces 15 137 15 [1,3,0,10,0,5,14,12,9,11,0,7,6,2] [] Required := by
  refine priced 9997 [(333,p 0x74e5a872d22d6826414834618830c2),(334,p 0x3a62d42d691e314824418820c2),(666,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step35226 : Forces 15 137 15 [1,3,0,10,0,5,0,12,9,11,14,7,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step28650 : Forces 15 137 14 [1,3,0,10,0,5,0,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step35222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35223⟩, True.intro⟩, step35224⟩, True.intro⟩, step35225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17215 : Forces 15 137 13 [1,3,0,10,0,5,0,12,9,11,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28650
  decide +kernel

theorem step17216 : Forces 15 137 13 [1,3,0,10,0,5,0,0,9,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step8192 : Forces 15 137 12 [1,3,0,10,0,5,0,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step17211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17212⟩, True.intro⟩, step17213⟩, True.intro⟩, step17214⟩, step17215⟩, True.intro⟩, True.intro⟩, step17216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8193 : Forces 15 137 12 [1,3,0,10,0,5,0,0,9,0,11,7,6,2] [] Required := by
  refine priced 10002 [(323,p 0x3a629255324e61e314824418820c2),(645,p 0x2e5a9255320e61e314824418820c2),(1290,p 0x2e52924d11ce61a31481c318818c2)] ?_
  decide +kernel

theorem step3526 : Forces 15 137 11 [1,3,0,10,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step8187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8188⟩, True.intro⟩, step8189⟩, True.intro⟩, step8190⟩, step8191⟩, True.intro⟩, step8192⟩, step8193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3527 : Forces 15 137 11 [1,3,0,0,10,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step3528 : Forces 15 137 11 [1,3,0,0,0,5,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step3529 : Forces 15 137 11 [1,3,0,0,0,5,0,10,9,0,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0xeba729231482a51cc4d134618830c2),(741,p 0xeb2529229482641cc3cd24418820c2),(370,p 0x5d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step3530 : Forces 15 137 11 [1,3,0,0,0,5,0,0,9,10,0,7,6,2] [] Required := by
  refine priced 9999 [(476,p 0xe9cb50e5a4baa51cc4cf34618830c2),(476,p 0xe98b50b5a4aa649cc3cd24418820c2),(477,p 0xb5ac99e39cc3491c318818c2)] ?_
  decide +kernel

theorem step3531 : Forces 15 137 11 [1,3,0,0,0,5,0,0,9,0,10,7,6,2] [] Required := by
  refine priced 10000 [(253,p 0x74e524cae51cc4d134618830c2),(127,p 0x64b5249a641cc3cd24418820c2),(759,p 0x64b5249a241cc3cd24418820c2),(127,p 0x64b5249a241cc3cd24318818c2),(126,p 0x5ca5249a239cc3cd1c318818c2),(254,p 0x54a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1857 : Forces 15 137 10 [1,3,0,0,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step3524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3525⟩, step3526⟩, step3527⟩, True.intro⟩, step3528⟩, step3529⟩, True.intro⟩, step3530⟩, step3531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3532 : Forces 15 137 11 [1,3,0,0,0,5,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3533 : Forces 15 137 11 [1,3,10,0,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step8194 : Forces 15 137 12 [1,3,0,10,0,5,0,0,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step8195 : Forces 15 137 12 [1,3,11,10,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8196 : Forces 15 137 12 [1,3,0,10,11,5,0,0,0,9,0,7,6,2] [] Required := by
  refine priced 10004 [(248,p 0x74e5a8caea94730939441c834618830c2),(49,p 0x74e5a8caea92730839439c834618830c2),(347,p 0x74e5a8caea92730839439c834518828c2),(247,p 0x74e5a8caaa92730839439c834518828c2),(50,p 0x74e5a8baa990730739439c834518828c2)] ?_
  decide +kernel

theorem step8197 : Forces 15 137 12 [1,3,0,10,0,5,11,0,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(238,p 0x74e5a8eae520e290626414834618830c2),(119,p 0x74e5a8caa520e250622394834618830c2),(953,p 0x74c5a8aaa4a0e21061e314824418820c2),(119,p 0x4c8420294a)] ?_
  decide +kernel

theorem step8198 : Forces 15 137 12 [1,3,0,10,0,5,0,11,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(208,p 0x74e5a8e96941528e626414834618830c2),(105,p 0x74e5a8d96941528e622394834618830c2),(104,p 0x74e5a8c94941528e622394834618830c2),(833,p 0x74c5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step17217 : Forces 15 137 13 [1,3,0,10,0,5,0,0,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step17218 : Forces 15 137 13 [1,3,12,10,0,5,0,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17219 : Forces 15 137 13 [1,3,0,10,12,5,0,0,11,9,0,7,6,2] [] Required := by
  refine priced 10005 [(87,p 0x3a72d439692ea94730939449c83c618830c2),(609,p 0x3a72d439692ea92730939439c834618830c2),(174,p 0xe96b5154c839839ca2c418820c2),(87,p 0x2d6b2639ce24318818c2),(869,p 0x2239ce)] ?_
  decide +kernel

theorem step35227 : Forces 15 137 15 [1,3,0,10,0,5,12,0,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35228 : Forces 15 137 15 [1,3,14,10,0,5,12,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step35229 : Forces 15 137 15 [1,3,0,10,14,5,12,0,11,9,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step40369 : Forces 15 137 17 [1,3,0,10,0,5,12,14,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40370 : Forces 15 137 17 [1,3,16,10,0,5,12,14,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step40371 : Forces 15 137 17 [1,3,0,10,16,5,12,14,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step40372 : Forces 15 137 17 [1,3,0,10,0,5,12,14,11,9,16,7,6,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step38463 : Forces 15 137 16 [1,3,0,10,0,5,12,14,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step40369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40370⟩, True.intro⟩, step40371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35230 : Forces 15 137 15 [1,3,0,10,0,5,12,14,11,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38463
  decide +kernel

theorem step35231 : Forces 15 137 15 [1,3,0,10,0,5,12,0,11,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28651 : Forces 15 137 14 [1,3,0,10,0,5,12,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35228⟩, True.intro⟩, step35229⟩, True.intro⟩, True.intro⟩, step35230⟩, True.intro⟩, True.intro⟩, step35231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17220 : Forces 15 137 13 [1,3,0,10,0,5,12,0,11,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28651
  decide +kernel

theorem step35232 : Forces 15 137 15 [1,3,0,10,0,5,0,12,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35233 : Forces 15 137 15 [1,3,14,10,0,5,0,12,11,9,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0xe96b51120e61e3148)] ?_
  decide +kernel

theorem step35234 : Forces 15 137 15 [1,3,0,10,14,5,0,12,11,9,0,7,6,2] [] Required := by
  refine priced 10003 [(541,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(135,p 0x1d396a1cb48b5a0a94730839439c834618830c2),(135,p 0x74e5a85ad24c939839ca24418820c2),(1081,p 0x739c18c6)] ?_
  decide +kernel

theorem step40373 : Forces 15 137 17 [1,3,0,10,0,5,14,12,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40374 : Forces 15 137 17 [1,3,16,10,0,5,14,12,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step40375 : Forces 15 137 17 [1,3,0,10,16,5,14,12,11,9,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step40376 : Forces 15 137 17 [1,3,0,10,0,5,14,12,11,9,16,7,6,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step38464 : Forces 15 137 16 [1,3,0,10,0,5,14,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step40373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40374⟩, True.intro⟩, step40375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35235 : Forces 15 137 15 [1,3,0,10,0,5,14,12,11,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38464
  decide +kernel

theorem step35236 : Forces 15 137 15 [1,3,0,10,0,5,0,12,11,9,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step28652 : Forces 15 137 14 [1,3,0,10,0,5,0,12,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35233⟩, True.intro⟩, step35234⟩, True.intro⟩, step35235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17221 : Forces 15 137 13 [1,3,0,10,0,5,0,12,11,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28652
  decide +kernel

theorem step17222 : Forces 15 137 13 [1,3,0,10,0,5,0,0,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step8199 : Forces 15 137 12 [1,3,0,10,0,5,0,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17218⟩, True.intro⟩, step17219⟩, True.intro⟩, step17220⟩, step17221⟩, True.intro⟩, True.intro⟩, step17222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8200 : Forces 15 137 12 [1,3,0,10,0,5,0,0,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step3534 : Forces 15 137 11 [1,3,0,10,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step8194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8195⟩, True.intro⟩, step8196⟩, True.intro⟩, step8197⟩, step8198⟩, step8199⟩, True.intro⟩, step8200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3535 : Forces 15 137 11 [1,3,0,0,10,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step3536 : Forces 15 137 11 [1,3,0,0,0,5,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step8201 : Forces 15 137 12 [1,3,0,0,0,5,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8202 : Forces 15 137 12 [1,3,11,0,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17223 : Forces 15 137 13 [1,3,0,11,0,5,0,10,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17224 : Forces 15 137 13 [1,3,12,11,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17225 : Forces 15 137 13 [1,3,0,11,12,5,0,10,0,9,0,7,6,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step17226 : Forces 15 137 13 [1,3,0,11,0,5,12,10,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(351,p 0x3a72d474b4a0524e292626414834618830c2),(877,p 0x1d316a2a525025271e314824418820c2),(176,p 0x5ad65494a0314a1c318818c2),(175,p 0x4a52)] ?_
  decide +kernel

theorem step35237 : Forces 15 137 15 [1,3,0,11,0,5,0,10,12,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35238 : Forces 15 137 15 [1,3,14,11,0,5,0,10,12,9,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0xe96b51120e61e3148)] ?_
  decide +kernel

theorem step35239 : Forces 15 137 15 [1,3,0,11,14,5,0,10,12,9,0,7,6,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step35240 : Forces 15 137 15 [1,3,0,11,0,5,14,10,12,9,0,7,6,2] [] Required := by
  refine priced 10002 [(351,p 0x74e5a872d22d6826414834618830c2),(877,p 0x1d316a1e314824418820c2),(176,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35241 : Forces 15 137 15 [1,3,0,11,0,5,0,10,12,9,14,7,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step28653 : Forces 15 137 14 [1,3,0,11,0,5,0,10,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35238⟩, True.intro⟩, step35239⟩, True.intro⟩, step35240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17227 : Forces 15 137 13 [1,3,0,11,0,5,0,10,12,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28653
  decide +kernel

theorem step17228 : Forces 15 137 13 [1,3,0,11,0,5,0,10,0,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8203 : Forces 15 137 12 [1,3,0,11,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17224⟩, True.intro⟩, step17225⟩, True.intro⟩, step17226⟩, True.intro⟩, step17227⟩, True.intro⟩, step17228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8204 : Forces 15 137 12 [1,3,0,0,11,5,0,10,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(486,p 0x74e5a8e98941528e612729134618830c2),(70,p 0x74e5a8d96941528e612729134618830c2),(138,p 0x74d5a8a94941320e610728d24418820c2),(139,p 0x74c5a8a94941120e60e728d24418820c2),(556,p 0x16b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step8205 : Forces 15 137 12 [1,3,0,0,0,5,11,10,0,9,0,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step17229 : Forces 15 137 13 [1,3,0,0,0,5,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step17230 : Forces 15 137 13 [1,3,12,0,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35242 : Forces 15 137 15 [1,3,0,12,0,5,0,10,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35243 : Forces 15 137 15 [1,3,14,12,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step35244 : Forces 15 137 15 [1,3,0,12,14,5,0,10,11,9,0,7,6,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step35245 : Forces 15 137 15 [1,3,0,12,0,5,14,10,11,9,0,7,6,2] [] Required := by
  refine priced 9999 [(400,p 0x74e5a872d2316826414834618830c2),(533,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35246 : Forces 15 137 15 [1,3,0,12,0,5,0,10,11,9,14,7,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step28654 : Forces 15 137 14 [1,3,0,12,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35243⟩, True.intro⟩, step35244⟩, True.intro⟩, step35245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17231 : Forces 15 137 13 [1,3,0,12,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28654
  decide +kernel

theorem step17232 : Forces 15 137 13 [1,3,0,0,12,5,0,10,11,9,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d4396916b41528e612728f34618830c2),(370,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step17233 : Forces 15 137 13 [1,3,0,0,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1d396a1cb48d5a05ace4d134618830c2),(247,p 0xe9cb50c5a45ad044f24418820c2),(1358,p 0x5ad63491c318818c2),(1729,p 0x2108)] ?_
  decide +kernel

theorem step17234 : Forces 15 137 13 [1,3,0,0,0,5,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step8206 : Forces 15 137 12 [1,3,0,0,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17230⟩, step17231⟩, step17232⟩, True.intro⟩, step17233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8207 : Forces 15 137 12 [1,3,0,0,0,5,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3537 : Forces 15 137 11 [1,3,0,0,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step8201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8202⟩, step8203⟩, step8204⟩, True.intro⟩, step8205⟩, True.intro⟩, step8206⟩, True.intro⟩, step8207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8208 : Forces 15 137 12 [1,3,0,0,0,5,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa49cc44f34518828c2),(2,p 0xe96b50b5a4aa641cc3cd24418820c2),(2,p 0xb5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step8209 : Forces 15 137 12 [1,3,11,0,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17235 : Forces 15 137 13 [1,3,0,11,0,5,0,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step17236 : Forces 15 137 13 [1,3,12,11,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17237 : Forces 15 137 13 [1,3,0,11,12,5,0,0,10,9,0,7,6,2] [] Required := by
  refine priced 10005 [(87,p 0x3a72d439692ea94730939449c83c618830c2),(609,p 0x3a72d439692ea92730939439c834618830c2),(174,p 0xe96b5154c839839ca2c418820c2),(87,p 0x2d6b2639ce24318818c2),(869,p 0x2239ce)] ?_
  decide +kernel

theorem step35247 : Forces 15 137 15 [1,3,0,11,0,5,12,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35248 : Forces 15 137 15 [1,3,14,11,0,5,12,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step35249 : Forces 15 137 15 [1,3,0,11,14,5,12,0,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step40377 : Forces 15 137 17 [1,3,0,11,0,5,12,14,10,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40378 : Forces 15 137 17 [1,3,16,11,0,5,12,14,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40379 : Forces 15 137 17 [1,3,0,11,16,5,12,14,10,9,0,7,6,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step40380 : Forces 15 137 17 [1,3,0,11,0,5,12,14,10,9,16,7,6,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step38465 : Forces 15 137 16 [1,3,0,11,0,5,12,14,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step40377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40378⟩, True.intro⟩, step40379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35250 : Forces 15 137 15 [1,3,0,11,0,5,12,14,10,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38465
  decide +kernel

theorem step35251 : Forces 15 137 15 [1,3,0,11,0,5,12,0,10,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28655 : Forces 15 137 14 [1,3,0,11,0,5,12,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35248⟩, True.intro⟩, step35249⟩, True.intro⟩, True.intro⟩, step35250⟩, True.intro⟩, True.intro⟩, step35251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17238 : Forces 15 137 13 [1,3,0,11,0,5,12,0,10,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28655
  decide +kernel

theorem step35252 : Forces 15 137 15 [1,3,0,11,0,5,0,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35253 : Forces 15 137 15 [1,3,14,11,0,5,0,12,10,9,0,7,6,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step35254 : Forces 15 137 15 [1,3,0,11,14,5,0,12,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step35255 : Forces 15 137 15 [1,3,0,11,0,5,14,12,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step35256 : Forces 15 137 15 [1,3,0,11,0,5,0,12,10,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step28656 : Forces 15 137 14 [1,3,0,11,0,5,0,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35253⟩, True.intro⟩, step35254⟩, True.intro⟩, step35255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17239 : Forces 15 137 13 [1,3,0,11,0,5,0,12,10,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28656
  decide +kernel

theorem step17240 : Forces 15 137 13 [1,3,0,11,0,5,0,0,10,9,12,7,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step8210 : Forces 15 137 12 [1,3,0,11,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17236⟩, True.intro⟩, step17237⟩, True.intro⟩, step17238⟩, step17239⟩, True.intro⟩, True.intro⟩, step17240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8211 : Forces 15 137 12 [1,3,0,0,11,5,0,0,10,9,0,7,6,2] [] Required := by
  refine priced 10000 [(538,p 0x74e5a872d25d528e612729134618830c2),(107,p 0x74e5a872d25d524e610728f34618830c2),(323,p 0x192d6a2688e730b1c318818c2),(107,p 0x192d6a2688e73091c318818c2),(323,p 0x2d6b2678e73091c318818c2)] ?_
  decide +kernel

theorem step17241 : Forces 15 137 13 [1,3,0,0,0,5,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step17242 : Forces 15 137 13 [1,3,12,0,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35257 : Forces 15 137 15 [1,3,0,12,0,5,11,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35258 : Forces 15 137 15 [1,3,14,12,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step35259 : Forces 15 137 15 [1,3,0,12,14,5,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step42047 : Forces 15 137 18 [1,3,0,12,0,5,11,14,10,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step42048 : Forces 15 137 18 [1,3,17,12,0,5,11,14,10,9,0,7,6,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step42049 : Forces 15 137 18 [1,3,0,12,17,5,11,14,10,9,0,7,6,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step42050 : Forces 15 137 18 [1,3,0,12,0,5,11,14,10,9,17,7,6,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step40381 : Forces 15 137 17 [1,3,0,12,0,5,11,14,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step42047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42048⟩, True.intro⟩, step42049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38466 : Forces 15 137 16 [1,3,0,12,0,5,11,14,10,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step40381
  decide +kernel

theorem step35260 : Forces 15 137 15 [1,3,0,12,0,5,11,14,10,9,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38466
  decide +kernel

theorem step35261 : Forces 15 137 15 [1,3,0,12,0,5,11,0,10,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28657 : Forces 15 137 14 [1,3,0,12,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step35257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35258⟩, True.intro⟩, step35259⟩, True.intro⟩, True.intro⟩, step35260⟩, True.intro⟩, True.intro⟩, step35261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17243 : Forces 15 137 13 [1,3,0,12,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28657
  decide +kernel

theorem step17244 : Forces 15 137 13 [1,3,0,0,12,5,11,0,10,9,0,7,6,2] [] Required := by
  refine priced 10001 [(625,p 0x3a72d439692e520e290612828f34518828c2),(937,p 0x2d6b1284091c318818c2),(1,p 0x5ad625081218c6),(625,p 0x5ad621081218c6),(312,p 0x2d6b1218c6),(625,p 0x2108)] ?_
  decide +kernel

theorem step17245 : Forces 15 137 13 [1,3,0,0,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1d396a1cb48d5a05ace4d134618830c2),(247,p 0xe9cb50c5a45ad044f24418820c2),(1358,p 0x5ad63491c318818c2),(1729,p 0x2108)] ?_
  decide +kernel

theorem step17246 : Forces 15 137 13 [1,3,0,0,0,5,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step8212 : Forces 15 137 12 [1,3,0,0,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step17241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17242⟩, step17243⟩, step17244⟩, True.intro⟩, True.intro⟩, step17245⟩, True.intro⟩, True.intro⟩, step17246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8213 : Forces 15 137 12 [1,3,0,0,0,5,0,11,10,9,0,7,6,2] [] Required := by
  refine priced 10004 [(333,p 0x74e5a872d231682a51cc4cf34618830c2),(223,p 0x74e5a872d231682a51cc44f34618830c2),(222,p 0x3a62d42d692649cc3cd24418820c2),(666,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8214 : Forces 15 137 12 [1,3,0,0,0,5,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3538 : Forces 15 137 11 [1,3,0,0,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step8208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8209⟩, step8210⟩, step8211⟩, True.intro⟩, step8212⟩, step8213⟩, True.intro⟩, True.intro⟩, step8214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3539 : Forces 15 137 11 [1,3,0,0,0,5,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x32baa49cc44f34518828c2),(2,p 0x2eaa641cc3cd24418820c2),(2,p 0x2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1858 : Forces 15 137 10 [1,3,0,0,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step3532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3533⟩, step3534⟩, step3535⟩, True.intro⟩, step3536⟩, step3537⟩, step3538⟩, True.intro⟩, step3539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1859 : Forces 15 137 10 [1,3,0,0,0,5,0,0,0,0,9,7,6,2] [] Required := by
  refine priced 9 [(1,p 0xcaeaa641cc3cd24418820c2),(1,p 0xbaa9a239cc34d1c318818c2)] ?_
  decide +kernel

theorem step1224 : Forces 15 137 9 [1,3,0,0,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step1851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1852⟩, step1853⟩, step1854⟩, True.intro⟩, step1855⟩, step1856⟩, step1857⟩, step1858⟩, step1859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step699 : Forces 15 137 8 [1,3,0,0,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step1224
  decide +kernel

theorem step384 : Forces 15 137 7 [1,3,0,0,0,0,5,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0x3aebaeb2b94839344f34518828c2),(2,p 0x3aebabaea9283913cd24418820c2),(2,p 0x3aeaeaaa990838f3491c318818c2),(3,p 0x735a)] ?_
  decide +kernel

end Pure15L137
