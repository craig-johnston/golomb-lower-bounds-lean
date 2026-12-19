import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16107 : Forces 16 158 13 [1,3,0,0,9,0,10,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step16108 : Forces 16 158 13 [1,3,12,0,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step16109 : Forces 16 158 13 [1,3,0,12,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7d92d492e520e4c831439882c518828c2),(278,p 0x1f7d92d492a4a0e44731439882c518828c2),(278,p 0x5ca528318c)] ?_
  decide +kernel

theorem step16110 : Forces 16 158 13 [1,3,0,0,9,12,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7d92d492a520e250610828f2c518828c2),(834,p 0x7575ca524990838b1c318818c2),(1666,p 0x2e5294)] ?_
  decide +kernel

theorem step16111 : Forces 16 158 13 [1,3,0,0,9,0,10,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7db2d4916a40a51c992628f2c518828c2),(477,p 0x657294a0c63091c318818c2),(952,p 0x5294)] ?_
  decide +kernel

theorem step21486 : Forces 16 158 15 [1,3,0,0,9,0,10,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21487 : Forces 16 158 15 [1,3,14,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step23312 : Forces 16 158 16 [1,3,0,14,9,0,10,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step23313 : Forces 16 158 16 [1,3,15,14,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7df3d6a1ab4972d072a418a1cc40c61863083182),(58,p 0x1f7ce5a862d25ca41c99062873103186),(174,p 0x1f7cd5a862d25ca41c99062873103186),(173,p 0xfbe6ad42d692e520e4c83143988),(405,p 0xfb65ad42d692a4a0e4473143188),(404,p 0x36b96b51321071e318a),(231,p 0x16b588420318c)] ?_
  decide +kernel

theorem step25193 : Forces 16 158 17 [1,3,0,14,9,15,10,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25194 : Forces 16 158 17 [1,3,16,14,9,15,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step25195 : Forces 16 158 17 [1,3,0,14,9,15,10,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step25996 : Forces 16 158 18 [1,3,0,14,9,15,10,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25997 : Forces 16 158 18 [1,3,17,14,9,15,10,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25998 : Forces 16 158 18 [1,3,0,14,9,15,10,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step25999 : Forces 16 158 18 [1,3,0,14,9,15,10,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 9 11 11 14 28 ?_
  decide +kernel

theorem step25196 : Forces 16 158 17 [1,3,0,14,9,15,10,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step25996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25197 : Forces 16 158 17 [1,3,0,14,9,15,10,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x172d6a26420e1c318818c2)] ?_
  decide +kernel

theorem step23314 : Forces 16 158 16 [1,3,0,14,9,15,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25195⟩, True.intro⟩, True.intro⟩, step25196⟩, step25197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23315 : Forces 16 158 16 [1,3,0,14,9,0,10,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step25198 : Forces 16 158 17 [1,3,0,14,9,0,10,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step25199 : Forces 16 158 17 [1,3,16,14,9,0,10,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step25200 : Forces 16 158 17 [1,3,0,14,9,16,10,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step25201 : Forces 16 158 17 [1,3,0,14,9,0,10,16,8,12,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63144c831439882c518828c2)] ?_
  decide +kernel

theorem step25202 : Forces 16 158 17 [1,3,0,14,9,0,10,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 9 11 11 14 27 ?_
  decide +kernel

theorem step23316 : Forces 16 158 16 [1,3,0,14,9,0,10,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step25198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25199⟩, True.intro⟩, True.intro⟩, step25200⟩, True.intro⟩, step25201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23317 : Forces 16 158 16 [1,3,0,14,9,0,10,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad435692e5a0e548314398834618830c2),(58,p 0x3e72d431692e520e4c8314398834518828c2),(174,p 0x3e6ad431692e520e4c8314398834518828c2),(173,p 0x3e6ad42d692e520e4c831439882c518828c2),(405,p 0x365ad42d692a4a0e447314318824418820c2),(404,p 0xb96b51321071e318a1c318818c2),(87,p 0x16b588420318c1c318818c2),(144,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step21488 : Forces 16 158 15 [1,3,0,14,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23313⟩, True.intro⟩, True.intro⟩, step23314⟩, True.intro⟩, step23315⟩, True.intro⟩, True.intro⟩, step23316⟩, step23317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23318 : Forces 16 158 16 [1,3,0,0,9,14,10,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290612828f34618830c2),(4,p 0xfbe6ad431692e520e250610828f34518828c2),(4,p 0x7d92d6a16b495250710830b24418820c2),(2,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step23319 : Forces 16 158 16 [1,3,15,0,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step23320 : Forces 16 158 16 [1,3,0,15,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step23321 : Forces 16 158 16 [1,3,0,0,9,14,10,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step25203 : Forces 16 158 17 [1,3,0,0,9,14,10,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(4,p 0x7cf62c6b1431892e520e250610828f34518828c2),(4,p 0xf98c595250710830b24418820c2),(2,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step25204 : Forces 16 158 17 [1,3,16,0,9,14,10,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step26000 : Forces 16 158 18 [1,3,0,16,9,14,10,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step26001 : Forces 16 158 18 [1,3,17,16,9,14,10,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step26002 : Forces 16 158 18 [1,3,0,16,9,14,10,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step26003 : Forces 16 158 18 [1,3,0,16,9,14,10,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step25205 : Forces 16 158 17 [1,3,0,16,9,14,10,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step26000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25206 : Forces 16 158 17 [1,3,0,0,9,14,10,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step25207 : Forces 16 158 17 [1,3,0,0,9,14,10,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 9 11 11 14 27 ?_
  decide +kernel

theorem step23322 : Forces 16 158 16 [1,3,0,0,9,14,10,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step25203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25204⟩, step25205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23323 : Forces 16 158 16 [1,3,0,0,9,14,10,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad435692e5a0e290610828f34618830c2),(58,p 0x3e72d431692e520e250610828f34518828c2),(174,p 0x3e6ad431692e520e250610828f34518828c2),(173,p 0x3e6ad42d692e520e250610828f2c518828c2),(405,p 0x1b2d6a16b495250710830d24418820c2),(404,p 0x5cb5a8990838b1c318818c2),(87,p 0x2d6b1084091c318818c2),(144,p 0x5ad621081218c6)] ?_
  decide +kernel

theorem step21489 : Forces 16 158 15 [1,3,0,0,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23319⟩, step23320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23321⟩, True.intro⟩, True.intro⟩, step23322⟩, step23323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21490 : Forces 16 158 15 [1,3,0,0,9,0,10,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x7df396a18b48b5a0990628f2c518828c2),(833,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step23324 : Forces 16 158 16 [1,3,0,0,9,0,10,0,8,12,14,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step23325 : Forces 16 158 16 [1,3,15,0,9,0,10,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step25208 : Forces 16 158 17 [1,3,0,15,9,0,10,0,8,12,14,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step25209 : Forces 16 158 17 [1,3,16,15,9,0,10,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step25210 : Forces 16 158 17 [1,3,0,15,9,16,10,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step25211 : Forces 16 158 17 [1,3,0,15,9,0,10,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step25212 : Forces 16 158 17 [1,3,0,15,9,0,10,0,8,12,14,16,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e549314398834618830c2),(4,p 0x2e520e4c8314398834518828c2),(4,p 0x15250722398a24418820c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step23326 : Forces 16 158 16 [1,3,0,15,9,0,10,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step25208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25209⟩, True.intro⟩, True.intro⟩, step25210⟩, True.intro⟩, step25211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23327 : Forces 16 158 16 [1,3,0,0,9,15,10,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step23328 : Forces 16 158 16 [1,3,0,0,9,0,10,15,8,12,14,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f3d8b1cc50c624990628f2c518828c2),(555,p 0xf9ec58c628990628f2c518828c2),(834,p 0xd63078c628b1c318818c2)] ?_
  decide +kernel

theorem step23329 : Forces 16 158 16 [1,3,0,0,9,0,10,0,8,12,14,15,6,5,2] [] Required := by
  refine collision 9 11 11 14 26 ?_
  decide +kernel

theorem step21491 : Forces 16 158 15 [1,3,0,0,9,0,10,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step23324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23325⟩, step23326⟩, True.intro⟩, step23327⟩, True.intro⟩, step23328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21492 : Forces 16 158 15 [1,3,0,0,9,0,10,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step19585 : Forces 16 158 14 [1,3,0,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21487⟩, step21488⟩, True.intro⟩, step21489⟩, True.intro⟩, step21490⟩, True.intro⟩, True.intro⟩, step21491⟩, step21492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16112 : Forces 16 158 13 [1,3,0,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19585
  decide +kernel

theorem step21493 : Forces 16 158 15 [1,3,0,0,9,0,10,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step21494 : Forces 16 158 15 [1,3,14,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step21495 : Forces 16 158 15 [1,3,0,14,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0xf9ec59b31492e520e4c831439882c518828c2),(238,p 0xf9ec5992d492a4a0e44731431882c518828c2),(1429,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step23330 : Forces 16 158 16 [1,3,0,0,9,14,10,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step23331 : Forces 16 158 16 [1,3,15,0,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step23332 : Forces 16 158 16 [1,3,0,15,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step23333 : Forces 16 158 16 [1,3,0,0,9,14,10,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step23334 : Forces 16 158 16 [1,3,0,0,9,14,10,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step23335 : Forces 16 158 16 [1,3,0,0,9,14,10,0,8,0,12,15,6,5,2] [] Required := by
  refine collision 4 7 10 13 33 ?_
  decide +kernel

theorem step21496 : Forces 16 158 15 [1,3,0,0,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step23330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23331⟩, step23332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23333⟩, True.intro⟩, step23334⟩, True.intro⟩, step23335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21497 : Forces 16 158 15 [1,3,0,0,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59b2d4916a40a51c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step23336 : Forces 16 158 16 [1,3,0,0,9,0,10,0,8,14,12,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step23337 : Forces 16 158 16 [1,3,15,0,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23338 : Forces 16 158 16 [1,3,0,15,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3e7b16358a2e520e4c831439882c518828c2),(172,p 0x3e7b16318a2a520e44731439882c518828c2),(345,p 0x10840631818c6)] ?_
  decide +kernel

theorem step23339 : Forces 16 158 16 [1,3,0,0,9,15,10,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step23340 : Forces 16 158 16 [1,3,0,0,9,0,10,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f3d8b1cc50c624990628f2c518828c2),(555,p 0xf9ec58c628990628f2c518828c2),(834,p 0xd63078c628b1c318818c2)] ?_
  decide +kernel

theorem step23341 : Forces 16 158 16 [1,3,0,0,9,0,10,0,8,14,12,15,6,5,2] [] Required := by
  refine collision 9 11 11 14 26 ?_
  decide +kernel

theorem step21498 : Forces 16 158 15 [1,3,0,0,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step23336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23337⟩, step23338⟩, True.intro⟩, step23339⟩, True.intro⟩, step23340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21499 : Forces 16 158 15 [1,3,0,0,9,0,10,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step19586 : Forces 16 158 14 [1,3,0,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step21493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21494⟩, step21495⟩, True.intro⟩, step21496⟩, True.intro⟩, step21497⟩, True.intro⟩, step21498⟩, True.intro⟩, step21499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16113 : Forces 16 158 13 [1,3,0,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19586
  decide +kernel

theorem step16114 : Forces 16 158 13 [1,3,0,0,9,0,10,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xfbe6a925cb41ca90628f34618830c2),(58,p 0xfba62925ca41c990628f34518828c2),(174,p 0xfb662925ca41c990628f34518828c2),(173,p 0xfb65a925ca41c990628f2c518828c2),(405,p 0xdae5a9254941c88e628d24418820c2),(404,p 0xbae52924c841c78c628b1c318818c2),(87,p 0x2e529421080c63091c318818c2),(144,p 0x5ca528421018c61218c6)] ?_
  decide +kernel

theorem step9969 : Forces 16 158 12 [1,3,0,0,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16108⟩, step16109⟩, True.intro⟩, step16110⟩, True.intro⟩, step16111⟩, True.intro⟩, step16112⟩, step16113⟩, step16114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4654 : Forces 16 158 11 [1,3,0,0,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9969
  decide +kernel

theorem step4655 : Forces 16 158 11 [1,3,0,0,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x3efb25a922d482a990628d2c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step16115 : Forces 16 158 13 [1,3,0,0,9,0,0,0,8,10,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4baea92628f34618830c2),(4,p 0x3ef9ab50c5a4baa990628f34518828c2),(4,p 0x3ec96b50b5a4aa688e628b24418820c2),(2,p 0x192d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step16116 : Forces 16 158 13 [1,3,12,0,9,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad644739c2108)] ?_
  decide +kernel

theorem step16117 : Forces 16 158 13 [1,3,0,12,9,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(260,p 0x1f7cf5a872d25d7549314418834618830c2),(259,p 0x1f7cd5a862d25d54c831439882c518828c2),(650,p 0x1f64b5a85ad25533c731431882c418820c2),(389,p 0xb5ac89e318c),(130,p 0x89e318c)] ?_
  decide +kernel

theorem step16118 : Forces 16 158 13 [1,3,0,0,9,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1f7cf5a86ad25d528e612728f34618830c2),(1111,p 0x6d72d6a2678e730b1c318818c2),(555,p 0x44739c2108)] ?_
  decide +kernel

theorem step21500 : Forces 16 158 15 [1,3,0,0,9,0,12,0,8,10,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21501 : Forces 16 158 15 [1,3,14,0,9,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step23342 : Forces 16 158 16 [1,3,0,14,9,0,12,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step23343 : Forces 16 158 16 [1,3,15,14,9,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step25213 : Forces 16 158 17 [1,3,0,14,9,15,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25214 : Forces 16 158 17 [1,3,16,14,9,15,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1f64b5a85ad254941c420c),(1,p 0xfb25ad42d69264a0e),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step25215 : Forces 16 158 17 [1,3,0,14,9,15,12,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step26004 : Forces 16 158 18 [1,3,0,14,9,15,12,0,8,10,16,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step26005 : Forces 16 158 18 [1,3,17,14,9,15,12,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step26146 : Forces 16 158 20 [1,3,0,14,9,15,12,17,8,10,16,0,6,5,2] [19] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631234618830c2),(4,p 0xf9ec58d628631234518828c2),(4,p 0x3e631624418820c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step26147 : Forces 16 158 20 [1,3,19,14,9,15,12,17,8,10,16,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 37 ?_
  decide +kernel

theorem step26148 : Forces 16 158 20 [1,3,0,14,9,15,12,17,8,10,16,19,6,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step26131 : Forces 16 158 19 [1,3,0,14,9,15,12,17,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step26146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26006 : Forces 16 158 18 [1,3,0,14,9,15,12,17,8,10,16,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step26131
  decide +kernel

theorem step26007 : Forces 16 158 18 [1,3,0,14,9,15,12,0,8,10,16,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 23 ?_
  decide +kernel

theorem step25216 : Forces 16 158 17 [1,3,0,14,9,15,12,0,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step26004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25217 : Forces 16 158 17 [1,3,0,14,9,15,12,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 11 14 27 ?_
  decide +kernel

theorem step23344 : Forces 16 158 16 [1,3,0,14,9,15,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25215⟩, True.intro⟩, True.intro⟩, step25216⟩, step25217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23345 : Forces 16 158 16 [1,3,0,14,9,0,12,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step25218 : Forces 16 158 17 [1,3,0,14,9,0,12,0,8,10,15,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step25219 : Forces 16 158 17 [1,3,16,14,9,0,12,0,8,10,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step25220 : Forces 16 158 17 [1,3,0,14,9,16,12,0,8,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step25221 : Forces 16 158 17 [1,3,0,14,9,0,12,16,8,10,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58d62863124c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step25222 : Forces 16 158 17 [1,3,0,14,9,0,12,0,8,10,15,16,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e549314398834618830c2),(4,p 0x2e520e4c8314398834518828c2),(4,p 0x15250722398a24418820c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step23346 : Forces 16 158 16 [1,3,0,14,9,0,12,0,8,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step25218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25219⟩, True.intro⟩, True.intro⟩, step25220⟩, True.intro⟩, step25221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23347 : Forces 16 158 16 [1,3,0,14,9,0,12,0,8,10,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad435692e5a0e548314398834618830c2),(58,p 0x3e72d431692e520e4c8314398834518828c2),(174,p 0x3e6ad431692e520e4c8314398834518828c2),(173,p 0x3e6ad42d692e520e4c831439882c518828c2),(405,p 0x365ad42d692a4a0e447314318824418820c2),(404,p 0xb96b51321071e318a1c318818c2),(87,p 0x16b588420318c1c318818c2),(144,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step21502 : Forces 16 158 15 [1,3,0,14,9,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23343⟩, True.intro⟩, True.intro⟩, step23344⟩, True.intro⟩, step23345⟩, True.intro⟩, True.intro⟩, step23346⟩, step23347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21503 : Forces 16 158 15 [1,3,0,0,9,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0xfbe7ad435692e520e290612828f34618830c2),(1111,p 0x1b5cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step21504 : Forces 16 158 15 [1,3,0,0,9,0,12,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x7df396a18b48b5a0990628f2c518828c2),(833,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step21505 : Forces 16 158 15 [1,3,0,0,9,0,12,0,8,10,14,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0xf9ec58e62863125ca41c990628f2c518828c2),(1,p 0x631821080c63091c318818c2),(4,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step21506 : Forces 16 158 15 [1,3,0,0,9,0,12,0,8,10,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41ca90628f34618830c2),(58,p 0x7ce5a862d25ca41c990628f34518828c2),(174,p 0x7cd5a862d25ca41c990628f34518828c2),(173,p 0x7cd5a85ad25ca41c990628f2c518828c2),(405,p 0x6cb5a85ad254941c88e628d24418820c2),(404,p 0x2e5ad44c841c78c628b1c318818c2),(87,p 0x5ad621080c63091c318818c2),(144,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step19587 : Forces 16 158 14 [1,3,0,0,9,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21501⟩, step21502⟩, True.intro⟩, step21503⟩, True.intro⟩, step21504⟩, True.intro⟩, True.intro⟩, step21505⟩, step21506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16119 : Forces 16 158 13 [1,3,0,0,9,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19587
  decide +kernel

theorem step16120 : Forces 16 158 13 [1,3,0,0,9,0,0,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(64,p 0x1f7cf5a86ad22d682ea92628f34618830c2),(641,p 0x1f7cd5a862d22d682a990628f2c518828c2),(577,p 0x6d72d6a2278c628b1c318818c2),(256,p 0x6d72d6a1e68c628b1c318818c2),(65,p 0x1b2d6b1e68c628b1c318818c2),(256,p 0x192d6b1e68c628b1c318818c2),(449,p 0x3c63182108)] ?_
  decide +kernel

theorem step16121 : Forces 16 158 13 [1,3,0,0,9,0,0,0,8,10,12,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x1f3d8b1ec50e624baea92628f34618830c2),(334,p 0x1f3d8b1cc50c624baa990628f2c518828c2),(1000,p 0xc63099e68c628b1c318818c2),(333,p 0x113c63182108),(1000,p 0x39ce)] ?_
  decide +kernel

theorem step16122 : Forces 16 158 13 [1,3,0,0,9,0,0,0,8,10,0,12,6,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step9970 : Forces 16 158 12 [1,3,0,0,9,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16116⟩, step16117⟩, True.intro⟩, step16118⟩, step16119⟩, step16120⟩, True.intro⟩, True.intro⟩, step16121⟩, step16122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4656 : Forces 16 158 11 [1,3,0,0,9,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9970
  decide +kernel

theorem step16123 : Forces 16 158 13 [1,3,0,0,9,0,0,0,8,0,10,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step16124 : Forces 16 158 13 [1,3,12,0,9,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5113c63182108)] ?_
  decide +kernel

theorem step16125 : Forces 16 158 13 [1,3,0,12,9,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3d8b3662925d54c8314398834518828c2),(1,p 0x14a5113c631818c6)] ?_
  decide +kernel

theorem step21507 : Forces 16 158 15 [1,3,0,0,9,12,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step21508 : Forces 16 158 15 [1,3,14,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc630529444739c2108)] ?_
  decide +kernel

theorem step21509 : Forces 16 158 15 [1,3,0,14,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(455,p 0xf9ec59f31492ea92730839439c834618830c2),(454,p 0xf9ec5992d492e992730839439c834518828c2),(1364,p 0x294a2239ce)] ?_
  decide +kernel

theorem step23348 : Forces 16 158 16 [1,3,0,0,9,12,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step23349 : Forces 16 158 16 [1,3,15,0,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step23350 : Forces 16 158 16 [1,3,0,15,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x3e7b1674c524b9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step25223 : Forces 16 158 17 [1,3,0,0,9,12,14,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step25224 : Forces 16 158 17 [1,3,16,0,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b52068a41852082902),(2,p 0x5294)] ?_
  decide +kernel

theorem step25225 : Forces 16 158 17 [1,3,0,16,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 37 ?_
  decide +kernel

theorem step25226 : Forces 16 158 17 [1,3,0,0,9,12,14,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step25227 : Forces 16 158 17 [1,3,0,0,9,12,14,15,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 15 29 ?_
  decide +kernel

theorem step23351 : Forces 16 158 16 [1,3,0,0,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step25223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25224⟩, step25225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25226⟩, True.intro⟩, step25227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23352 : Forces 16 158 16 [1,3,0,0,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf62c7b1435892e520e250612828f34618830c2),(1,p 0x358c12840b1c318818c2),(1,p 0x21081218c6)] ?_
  decide +kernel

theorem step23353 : Forces 16 158 16 [1,3,0,0,9,12,14,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 11 14 26 ?_
  decide +kernel

theorem step21510 : Forces 16 158 15 [1,3,0,0,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step23348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23349⟩, step23350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23351⟩, True.intro⟩, step23352⟩, True.intro⟩, step23353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23354 : Forces 16 158 16 [1,3,0,0,9,12,0,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e612728f34618830c2),(4,p 0xf9ec59b314916a41524e610728f34518828c2),(4,p 0xf98c5972d4914a41320e60e728b24418820c2),(2,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step23355 : Forces 16 158 16 [1,3,15,0,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step23356 : Forces 16 158 16 [1,3,0,15,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x7cf62ce98a48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step25228 : Forces 16 158 17 [1,3,0,0,9,12,15,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step25229 : Forces 16 158 17 [1,3,16,0,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b52068a41852082902),(2,p 0x5294)] ?_
  decide +kernel

theorem step25230 : Forces 16 158 17 [1,3,0,16,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 37 ?_
  decide +kernel

theorem step26008 : Forces 16 158 18 [1,3,0,0,9,12,15,14,8,16,10,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c48f34618830c2),(4,p 0x3e7b16358a18c48f34518828c2),(4,p 0xf98c58b24418820c2),(2,p 0x18c6091c318818c2)] ?_
  decide +kernel

theorem step26009 : Forces 16 158 18 [1,3,17,0,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step26010 : Forces 16 158 18 [1,3,0,17,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step26011 : Forces 16 158 18 [1,3,0,0,9,12,15,14,8,16,10,17,6,5,2] [] Required := by
  refine collision 7 10 10 14 38 ?_
  decide +kernel

theorem step25231 : Forces 16 158 17 [1,3,0,0,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step26008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26009⟩, step26010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25232 : Forces 16 158 17 [1,3,0,0,9,12,15,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 15 29 ?_
  decide +kernel

theorem step23357 : Forces 16 158 16 [1,3,0,0,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step25228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25229⟩, step25230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25231⟩, True.intro⟩, step25232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23358 : Forces 16 158 16 [1,3,0,0,9,12,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x3e7b163d8a1ac49724e612728f34618830c2),(172,p 0x318c0e73891c318818c2),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step23359 : Forces 16 158 16 [1,3,0,0,9,12,0,14,8,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step21511 : Forces 16 158 15 [1,3,0,0,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step23354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23355⟩, step23356⟩, True.intro⟩, True.intro⟩, step23357⟩, True.intro⟩, True.intro⟩, step23358⟩, True.intro⟩, step23359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21512 : Forces 16 158 15 [1,3,0,0,9,12,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0xf9ec58f6286b125d728e612728f34618830c2),(172,p 0xc63088e73891c318818c2),(345,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step21513 : Forces 16 158 15 [1,3,0,0,9,12,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e612728f34618830c2),(4,p 0x3662925d524e610728f34518828c2),(4,p 0x2e5a9255320e60e728b24418820c2),(2,p 0xa52888e73891c318818c2)] ?_
  decide +kernel

theorem step19588 : Forces 16 158 14 [1,3,0,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step21507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21508⟩, step21509⟩, True.intro⟩, True.intro⟩, step21510⟩, step21511⟩, True.intro⟩, step21512⟩, True.intro⟩, step21513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16126 : Forces 16 158 13 [1,3,0,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19588
  decide +kernel

theorem step21514 : Forces 16 158 15 [1,3,0,0,9,0,12,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step21515 : Forces 16 158 15 [1,3,14,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step21516 : Forces 16 158 15 [1,3,0,14,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0xf9ec59b31492e520e4c831439882c518828c2),(238,p 0xf9ec5992d492a4a0e44731431882c518828c2),(1429,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step23360 : Forces 16 158 16 [1,3,0,0,9,14,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step23361 : Forces 16 158 16 [1,3,15,0,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step23362 : Forces 16 158 16 [1,3,0,15,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x3e7b166cc524b948389418420a34518828c2),(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step23363 : Forces 16 158 16 [1,3,0,0,9,14,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step23364 : Forces 16 158 16 [1,3,0,0,9,14,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step23365 : Forces 16 158 16 [1,3,0,0,9,14,12,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 11 14 26 ?_
  decide +kernel

theorem step21517 : Forces 16 158 15 [1,3,0,0,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step23360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23361⟩, step23362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23363⟩, True.intro⟩, step23364⟩, True.intro⟩, step23365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21518 : Forces 16 158 15 [1,3,0,0,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59b2d4916a40a51c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step21519 : Forces 16 158 15 [1,3,0,0,9,0,12,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0xf9ec58e62863125ca41c990628f2c518828c2),(1,p 0x631821080c63091c318818c2),(4,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step21520 : Forces 16 158 15 [1,3,0,0,9,0,12,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step19589 : Forces 16 158 14 [1,3,0,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step21514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21515⟩, step21516⟩, True.intro⟩, step21517⟩, True.intro⟩, step21518⟩, True.intro⟩, step21519⟩, True.intro⟩, step21520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16127 : Forces 16 158 13 [1,3,0,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19589
  decide +kernel

theorem step16128 : Forces 16 158 13 [1,3,0,0,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b365a922d482a990628d2c518828c2),(1,p 0x14a50f18c61218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step16129 : Forces 16 158 13 [1,3,0,0,9,0,0,0,8,12,10,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x1f3d8b1ec50e624baea92628f34618830c2),(334,p 0x1f3d8b1cc50c624baa990628f2c518828c2),(1000,p 0xc63099e68c628b1c318818c2),(333,p 0x113c63182108),(1000,p 0x39ce)] ?_
  decide +kernel

theorem step16130 : Forces 16 158 13 [1,3,0,0,9,0,0,0,8,0,10,12,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step9971 : Forces 16 158 12 [1,3,0,0,9,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step16123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16124⟩, step16125⟩, True.intro⟩, step16126⟩, step16127⟩, step16128⟩, True.intro⟩, step16129⟩, True.intro⟩, step16130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4657 : Forces 16 158 11 [1,3,0,0,9,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9971
  decide +kernel

theorem step4658 : Forces 16 158 11 [1,3,0,0,9,0,0,0,8,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x1f7cb524baa990628f34518828c2),(155,p 0x1f6cb524baa990628f34518828c2),(56,p 0x1f5cb524ba698e628d2c418820c2),(84,p 0x1f5cb524aa688e628d24418820c2),(113,p 0x195cb524aa688e628b24418820c2),(84,p 0x195cb5249a688e628b24418820c2),(168,p 0x175ca5249a278e628b24318818c2),(29,p 0x175ca52499e78c628b24318818c2),(168,p 0x175ca52499e78c628b1c318818c2),(225,p 0xbaa52924cf1cc61218c6),(140,p 0xbaa52924cf18c61218c6),(56,p 0x2e52944cf18c61218c6),(590,p 0x2e529444f18c61218c6)] ?_
  decide +kernel

end Pure16L158
