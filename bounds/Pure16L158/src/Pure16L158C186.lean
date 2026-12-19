import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16227 : Forces 16 158 13 [1,3,0,0,0,0,9,0,10,8,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step16228 : Forces 16 158 13 [1,3,12,0,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step21605 : Forces 16 158 15 [1,3,0,12,0,0,9,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step21606 : Forces 16 158 15 [1,3,14,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step23492 : Forces 16 158 16 [1,3,0,12,14,0,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step23493 : Forces 16 158 16 [1,3,15,12,14,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step25318 : Forces 16 158 17 [1,3,0,12,14,15,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25319 : Forces 16 158 17 [1,3,16,12,14,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1f64b5a85ad254941c420c),(1,p 0xfb25ad42d69264a0e),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step25320 : Forces 16 158 17 [1,3,0,12,14,15,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step25321 : Forces 16 158 17 [1,3,0,12,14,15,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step25322 : Forces 16 158 17 [1,3,0,12,14,15,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 11 15 29 ?_
  decide +kernel

theorem step23494 : Forces 16 158 16 [1,3,0,12,14,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25320⟩, True.intro⟩, True.intro⟩, step25321⟩, step25322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23495 : Forces 16 158 16 [1,3,0,12,14,0,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3ef9ab50c5a45ad04c831439882c518828c2),(953,p 0xfb25ad42d6922398a24418820c2),(952,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23496 : Forces 16 158 16 [1,3,0,12,14,0,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62c731431892e520e4c831439882c518828c2),(1111,p 0xf98c59525071e398a24418820c2),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step23497 : Forces 16 158 16 [1,3,0,12,14,0,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 11 14 26 ?_
  decide +kernel

theorem step21607 : Forces 16 158 15 [1,3,0,12,14,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23493⟩, True.intro⟩, True.intro⟩, step23494⟩, True.intro⟩, step23495⟩, True.intro⟩, True.intro⟩, step23496⟩, step23497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23498 : Forces 16 158 16 [1,3,0,12,0,14,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step23499 : Forces 16 158 16 [1,3,15,12,0,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step25323 : Forces 16 158 17 [1,3,0,12,15,14,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25324 : Forces 16 158 17 [1,3,16,12,15,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1f64b5a85ad254941c420c),(1,p 0xfb25ad42d69264a0e),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step25325 : Forces 16 158 17 [1,3,0,12,15,14,9,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f6cb5a85ad224418820c2),(1666,p 0x5ad6)] ?_
  decide +kernel

theorem step26036 : Forces 16 158 18 [1,3,0,12,15,14,9,0,10,8,16,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step26037 : Forces 16 158 18 [1,3,17,12,15,14,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step26038 : Forces 16 158 18 [1,3,0,12,15,14,9,17,10,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step26039 : Forces 16 158 18 [1,3,0,12,15,14,9,0,10,8,16,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step25326 : Forces 16 158 17 [1,3,0,12,15,14,9,0,10,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step26036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25327 : Forces 16 158 17 [1,3,0,12,15,14,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 11 15 29 ?_
  decide +kernel

theorem step23500 : Forces 16 158 16 [1,3,0,12,15,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25325⟩, True.intro⟩, True.intro⟩, step25326⟩, step25327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23501 : Forces 16 158 16 [1,3,0,12,0,14,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xfb65ad42d691e314824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step23502 : Forces 16 158 16 [1,3,0,12,0,14,9,0,10,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step23503 : Forces 16 158 16 [1,3,0,12,0,14,9,0,10,8,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad435692e5a0e290622394834618830c2),(58,p 0x3e72d431692e520e250622394834518828c2),(174,p 0x3e6ad431692e520e250622394834518828c2),(173,p 0x3e6ad42d692e520e25062239482c518828c2),(405,p 0x365ad42d692a4a0e21061e314824418820c2),(404,p 0xb96b51321071a29481c318818c2),(87,p 0x16b588420294a1c318818c2),(144,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step21608 : Forces 16 158 15 [1,3,0,12,0,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23499⟩, True.intro⟩, step23500⟩, True.intro⟩, True.intro⟩, step23501⟩, True.intro⟩, True.intro⟩, step23502⟩, step23503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21609 : Forces 16 158 15 [1,3,0,12,0,0,9,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0xfbe7ad4356916b40b59caa239482c518828c2),(641,p 0x3ec96b50b5a489e294824418820c2),(513,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step21610 : Forces 16 158 15 [1,3,0,12,0,0,9,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cf62c6b145ca41c99e39482c518828c2),(1,p 0x421034529418c6)] ?_
  decide +kernel

theorem step21611 : Forces 16 158 15 [1,3,0,12,0,0,9,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41caa2394834618830c2),(58,p 0x7ce5a862d25ca41c9a2394834518828c2),(174,p 0x7cd5a862d25ca41c9a2394834518828c2),(173,p 0x7cd5a85ad25ca41c9a239482c518828c2),(405,p 0x6cb5a85ad254941c89e314824418820c2),(404,p 0x2e5ad44c841c79a29481c318818c2),(87,p 0x5ad621081a294a1c318818c2),(144,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step19602 : Forces 16 158 14 [1,3,0,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21606⟩, True.intro⟩, step21607⟩, step21608⟩, True.intro⟩, step21609⟩, True.intro⟩, True.intro⟩, step21610⟩, step21611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16229 : Forces 16 158 13 [1,3,0,12,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19602
  decide +kernel

theorem step21612 : Forces 16 158 15 [1,3,0,0,12,0,9,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21613 : Forces 16 158 15 [1,3,14,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step23504 : Forces 16 158 16 [1,3,0,14,12,0,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step23505 : Forces 16 158 16 [1,3,15,14,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step25328 : Forces 16 158 17 [1,3,0,14,12,15,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25329 : Forces 16 158 17 [1,3,16,14,12,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4210)] ?_
  decide +kernel

theorem step25330 : Forces 16 158 17 [1,3,0,14,12,15,9,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step25331 : Forces 16 158 17 [1,3,0,14,12,15,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step25332 : Forces 16 158 17 [1,3,0,14,12,15,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 11 14 27 ?_
  decide +kernel

theorem step23506 : Forces 16 158 16 [1,3,0,14,12,15,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25330⟩, True.intro⟩, True.intro⟩, step25331⟩, step25332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23507 : Forces 16 158 16 [1,3,0,14,12,0,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3ef9eb50c5a45ad04c831439882c518828c2),(1905,p 0x6d72d6a1e318a1c318818c2)] ?_
  decide +kernel

theorem step23508 : Forces 16 158 16 [1,3,0,14,12,0,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e520e4c831439882c518828c2),(370,p 0x18c608420318c1c318818c2),(2222,p 0x10840631818c6)] ?_
  decide +kernel

theorem step23509 : Forces 16 158 16 [1,3,0,14,12,0,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 11 14 26 ?_
  decide +kernel

theorem step21614 : Forces 16 158 15 [1,3,0,14,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23505⟩, True.intro⟩, True.intro⟩, step23506⟩, True.intro⟩, step23507⟩, True.intro⟩, True.intro⟩, step23508⟩, step23509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21615 : Forces 16 158 15 [1,3,0,0,12,14,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0xfbe7ad431692e520e250610828f2c518828c2),(1538,p 0x1b5cb5a8990838b1c318818c2),(257,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step21616 : Forces 16 158 15 [1,3,0,0,12,0,9,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x7df396a18b48b5a0990628f2c518828c2),(833,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step21617 : Forces 16 158 15 [1,3,0,0,12,0,9,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0xf9ec58e62863125ca41c990628f2c518828c2),(370,p 0x6b184c841c78c628b1c318818c2),(370,p 0x631821080e63091c318818c2),(1112,p 0x421018c61218c6),(370,p 0x63182108)] ?_
  decide +kernel

theorem step21618 : Forces 16 158 15 [1,3,0,0,12,0,9,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41ca90628f34618830c2),(58,p 0x7ce5a862d25ca41c990628f34518828c2),(174,p 0x7cd5a862d25ca41c990628f34518828c2),(173,p 0x7cd5a85ad25ca41c990628f2c518828c2),(405,p 0x6cb5a85ad254941c88e628d24418820c2),(404,p 0x2e5ad44c841c78c628b1c318818c2),(87,p 0x5ad621080c63091c318818c2),(144,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step19603 : Forces 16 158 14 [1,3,0,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21613⟩, step21614⟩, True.intro⟩, step21615⟩, True.intro⟩, step21616⟩, True.intro⟩, True.intro⟩, step21617⟩, step21618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16230 : Forces 16 158 13 [1,3,0,0,12,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19603
  decide +kernel

theorem step21619 : Forces 16 158 15 [1,3,0,0,0,12,9,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41c520c4cf34618830c2),(4,p 0x1f7cd5a862d25ca41c4a0c44f34518828c2),(4,p 0x1f64b5a85ad254941c420c3cb24418820c2),(2,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step21620 : Forces 16 158 15 [1,3,14,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step23510 : Forces 16 158 16 [1,3,0,14,0,12,9,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step23511 : Forces 16 158 16 [1,3,15,14,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step25333 : Forces 16 158 17 [1,3,0,14,15,12,9,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25334 : Forces 16 158 17 [1,3,16,14,15,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1f64b5a85ad254941c420c),(1,p 0xfb25ad42d69264a0e),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step25335 : Forces 16 158 17 [1,3,0,14,15,12,9,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3ef9eb50c5a45ad02c518828c2),(1905,p 0xdae5ad41c318818c2)] ?_
  decide +kernel

theorem step26040 : Forces 16 158 18 [1,3,0,14,15,12,9,0,10,8,16,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step26041 : Forces 16 158 18 [1,3,17,14,15,12,9,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step26042 : Forces 16 158 18 [1,3,0,14,15,12,9,17,10,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step26043 : Forces 16 158 18 [1,3,0,14,15,12,9,0,10,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step25336 : Forces 16 158 17 [1,3,0,14,15,12,9,0,10,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step26040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25337 : Forces 16 158 17 [1,3,0,14,15,12,9,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 11 15 29 ?_
  decide +kernel

theorem step23512 : Forces 16 158 16 [1,3,0,14,15,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25335⟩, True.intro⟩, True.intro⟩, step25336⟩, step25337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23513 : Forces 16 158 16 [1,3,0,14,0,12,9,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xfb65ad42d691e314824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step23514 : Forces 16 158 16 [1,3,0,14,0,12,9,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x7cf62c7b1431892e520e290622394834518828c2),(1034,p 0x18c608420294a1c318818c2),(1379,p 0x8420294a)] ?_
  decide +kernel

theorem step23515 : Forces 16 158 16 [1,3,0,14,0,12,9,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step21621 : Forces 16 158 15 [1,3,0,14,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23511⟩, True.intro⟩, step23512⟩, True.intro⟩, True.intro⟩, step23513⟩, True.intro⟩, True.intro⟩, step23514⟩, step23515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21622 : Forces 16 158 15 [1,3,0,0,14,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad435692e520e290610828f2c518828c2),(1429,p 0x1b5cb5a8990838b1c318818c2),(476,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step21623 : Forces 16 158 15 [1,3,0,0,0,12,9,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x1f64b5a85ad23cb24318818c2),(1428,p 0xdae5ad43491c318818c2),(1429,p 0x2d6b162108)] ?_
  decide +kernel

theorem step21624 : Forces 16 158 15 [1,3,0,0,0,12,9,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b125cb41c520c44f2c518828c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108162108)] ?_
  decide +kernel

theorem step21625 : Forces 16 158 15 [1,3,0,0,0,12,9,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41c520c44f34618830c2),(58,p 0x7ce5a862d25ca41c4a0c44f34518828c2),(174,p 0x7cd5a862d25ca41c4a0c44f34518828c2),(173,p 0x7cd5a85ad25ca41c4a0c44f2c518828c2),(405,p 0x6cb5a85ad254941c420c3cd24418820c2),(404,p 0x172d6a26420e34b1c318818c2),(87,p 0xb5ac42102c91c318818c2),(144,p 0x16b58842059218c6)] ?_
  decide +kernel

theorem step19604 : Forces 16 158 14 [1,3,0,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21620⟩, step21621⟩, step21622⟩, True.intro⟩, True.intro⟩, step21623⟩, True.intro⟩, True.intro⟩, step21624⟩, step21625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16231 : Forces 16 158 13 [1,3,0,0,0,12,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19604
  decide +kernel

theorem step16232 : Forces 16 158 13 [1,3,0,0,0,0,9,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x1f7cf5a86ad22d6816b3954cf2c518828c2),(641,p 0x7d92d6a16b4913cb24418820c2),(513,p 0x2d6b162108)] ?_
  decide +kernel

theorem step16233 : Forces 16 158 13 [1,3,0,0,0,0,9,0,10,8,12,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x1f3d8b1ec50d624b96839544f34518828c2),(2,p 0x318c10840d2c91c318818c2),(2,p 0x84206962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step16234 : Forces 16 158 13 [1,3,0,0,0,0,9,0,10,8,0,12,6,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step9984 : Forces 16 158 12 [1,3,0,0,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16228⟩, step16229⟩, step16230⟩, step16231⟩, True.intro⟩, step16232⟩, True.intro⟩, True.intro⟩, step16233⟩, step16234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4719 : Forces 16 158 11 [1,3,0,0,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9984
  decide +kernel

theorem step4720 : Forces 16 158 11 [1,3,0,0,0,0,9,0,0,8,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x3e7b163d8a32b96839544f34518828c2),(1,p 0x3e7b163d8a2eb94839344f34518828c2),(1,p 0xa90840f2c91c318818c2),(2,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step4721 : Forces 16 158 11 [1,3,0,0,0,0,9,0,0,8,0,10,6,5,2] [] Required := by
  refine priced 10003 [(233,p 0x1f3d6a32b94839544f2c518828c2),(465,p 0x1b316a2ea9483913cd2c418820c2),(116,p 0x1b316a2ea9283913cd2c418820c2),(465,p 0x1b316a2ea9283913cd24418820c2),(349,p 0x172d6a2a890838f3cb1c318818c2)] ?_
  decide +kernel

theorem step4722 : Forces 16 158 11 [1,3,0,0,0,0,0,9,0,8,0,0,6,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a325a505d54cf34618830c2),(4,p 0x7df356a325a5055344f34518828c2),(4,p 0x7d92d6a2e52504d13cb24418820c2),(2,p 0x64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step4723 : Forces 16 158 11 [1,3,10,0,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 15 13 ?_
  decide +kernel

theorem step4724 : Forces 16 158 11 [1,3,0,10,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(333,p 0x3ef9ab5172d282a9a239482c518828c2),(334,p 0x3ef9ab5172d282a99e31482c518828c2),(666,p 0x3ec96b51529282289a314824418820c2),(1334,p 0x16b5894a479a294a)] ?_
  decide +kernel

theorem step4725 : Forces 16 158 11 [1,3,0,0,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(81,p 0x3ef9eb5192d282a990628f34618830c2),(163,p 0x3ef9eb5192d282a990628f34518828c2),(81,p 0x3ef9ab5172d282a990628f34518828c2),(407,p 0x3ef9ab5172d282a990628f2c518828c2),(731,p 0x36b96b51525282278c628b1c318818c2),(244,p 0x36b96b51525282268c628b1c318818c2),(244,p 0x1294863182108)] ?_
  decide +kernel

theorem step16235 : Forces 16 158 13 [1,3,0,0,0,10,0,9,0,8,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step16236 : Forces 16 158 13 [1,3,12,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step21626 : Forces 16 158 15 [1,3,0,12,0,10,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96941728e626394834618830c2),(4,p 0x1f7cd5a8c96941524e622394834518828c2),(4,p 0x1f64b5a8b94941320e61e294824418820c2),(2,p 0x192d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step21627 : Forces 16 158 15 [1,3,14,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b12948739c294a)] ?_
  decide +kernel

theorem step21628 : Forces 16 158 15 [1,3,0,12,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0xfbe7ad464b4a0a94730839441c834618830c2),(277,p 0x7d92d6a2e52504c839839ca24418820c2),(278,p 0x3ec96b51729282241cc24418820c2),(556,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step23516 : Forces 16 158 16 [1,3,0,12,0,10,14,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad464b4a05a4e292626394834618830c2),(4,p 0xfbe6ad464b4a0524e252622394834518828c2),(4,p 0x7d92d6a2e525025271e294824418820c2),(2,p 0xc96b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step23517 : Forces 16 158 16 [1,3,15,12,0,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5894a4294a)] ?_
  decide +kernel

theorem step23518 : Forces 16 158 16 [1,3,0,12,15,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3ef9eb5192d2816938a4984a4a34618830c2),(278,p 0x1f7cf5a8c96940a49c524c34618830c2),(555,p 0xfb25ad45ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step23519 : Forces 16 158 16 [1,3,0,12,0,10,14,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step23520 : Forces 16 158 16 [1,3,0,12,0,10,14,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step23521 : Forces 16 158 16 [1,3,0,12,0,10,14,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad46cb4a05a4e292622394834618830c2),(58,p 0x3e72d464b4a0524e252622394834518828c2),(174,p 0x3e6ad464b4a0524e252622394834518828c2),(173,p 0x3e6ad45cb4a0524e25262239482c518828c2),(405,p 0x1b2d6a2e525025271e314824418820c2),(404,p 0xb96b51525281a29481c318818c2),(87,p 0x16b5894a4294a1c318818c2),(144,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step21629 : Forces 16 158 15 [1,3,0,12,0,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23517⟩, True.intro⟩, step23518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23519⟩, True.intro⟩, step23520⟩, step23521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21630 : Forces 16 158 15 [1,3,0,12,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0xfbe7ad4356916b41728e626414834618830c2),(238,p 0xfbe7ad4316916b41528e622394834618830c2),(714,p 0x7d92d6a16b49320e61a314824418820c2),(477,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step23522 : Forces 16 158 16 [1,3,0,12,0,10,0,9,0,8,14,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f628c96941728e626394834618830c2),(4,p 0xf9ec58d628c96941524e622394834518828c2),(4,p 0x7cc62cb94941320e61e294824418820c2),(2,p 0x318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step23523 : Forces 16 158 16 [1,3,15,12,0,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948739c294a)] ?_
  decide +kernel

theorem step23524 : Forces 16 158 16 [1,3,0,12,15,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x7cf62c7b145cb4a0a92730839439c834518828c2),(1667,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step25338 : Forces 16 158 17 [1,3,0,12,0,10,15,9,0,8,14,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1464b4a05a4e292626394834618830c2),(4,p 0x7cf62c6b1464b4a0524e252622394834518828c2),(4,p 0x1f318b2e525025271e294824418820c2),(2,p 0x18c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step25339 : Forces 16 158 17 [1,3,16,12,0,10,15,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 10005 [(455,p 0x3e7b163d8a2e5a5029271293111ca40c51852882942),(909,p 0xf98c59529281a2948),(2272,p 0x94a4294a)] ?_
  decide +kernel

theorem step25340 : Forces 16 158 17 [1,3,0,12,16,10,15,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0xf9ec58f628b96940a49c4a4c34518828c2),(1667,p 0x94a418c6)] ?_
  decide +kernel

theorem step25341 : Forces 16 158 17 [1,3,0,12,0,10,15,9,16,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step25342 : Forces 16 158 17 [1,3,0,12,0,10,15,9,0,8,14,16,6,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step23525 : Forces 16 158 16 [1,3,0,12,0,10,15,9,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step25338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25339⟩, True.intro⟩, step25340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25341⟩, True.intro⟩, True.intro⟩, step25342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23526 : Forces 16 158 16 [1,3,0,12,0,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3e7b163d8a18c49528e622394834618830c2),(667,p 0xf9ac59320e61a314824418820c2),(333,p 0xf98c59120e61a314824418820c2),(1667,p 0x739c294a)] ?_
  decide +kernel

theorem step23527 : Forces 16 158 16 [1,3,0,12,0,10,0,9,0,8,14,15,6,5,2] [] Required := by
  refine priced 118 [(4,p 0xc96941728e626394834618830c2),(4,p 0xc96941524e622394834518828c2),(4,p 0xb94941320e61e294824418820c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step21631 : Forces 16 158 15 [1,3,0,12,0,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step23522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23523⟩, True.intro⟩, step23524⟩, True.intro⟩, step23525⟩, True.intro⟩, step23526⟩, True.intro⟩, True.intro⟩, step23527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21632 : Forces 16 158 15 [1,3,0,12,0,10,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a8d96941728e622394834618830c2),(58,p 0x7ce5a8c96941524e622394834518828c2),(174,p 0x7cd5a8c96941524e622394834518828c2),(173,p 0x7cd5a8b96941524e62239482c518828c2),(405,p 0x6cb5a8b94941320e61e314824418820c2),(404,p 0x5cb5a8a9294111ce61a29481c318818c2),(87,p 0x2d6b12948739c294a1c318818c2),(144,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step19605 : Forces 16 158 14 [1,3,0,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21627⟩, True.intro⟩, step21628⟩, True.intro⟩, step21629⟩, True.intro⟩, step21630⟩, True.intro⟩, step21631⟩, step21632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16237 : Forces 16 158 13 [1,3,0,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19605
  decide +kernel

theorem step16238 : Forces 16 158 13 [1,3,0,0,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1f7cf5a8c96941528e612728f34618830c2),(666,p 0xdae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step21633 : Forces 16 158 15 [1,3,0,0,0,10,12,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49c524c4cf34618830c2),(4,p 0x1f7cd5a8c96940a49c4a4c44f34518828c2),(4,p 0xfb25ad45ca4a04a4e3cb24418820c2),(2,p 0x64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step21634 : Forces 16 158 15 [1,3,14,0,0,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1053,p 0x3ec98b51529281e58841842082102),(526,p 0x36c96b51525281a58841842082102),(2105,p 0xcae5ad429291a2108)] ?_
  decide +kernel

theorem step23528 : Forces 16 158 16 [1,3,0,14,0,10,12,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad464b4a05a4e292626394834618830c2),(4,p 0xfbe6ad464b4a0524e252622394834518828c2),(4,p 0x7d92d6a2e525025271e294824418820c2),(2,p 0xc96b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step23529 : Forces 16 158 16 [1,3,15,14,0,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5894a4294a)] ?_
  decide +kernel

theorem step25343 : Forces 16 158 17 [1,3,0,14,15,10,12,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d2816938a4984a4a34618830c2),(4,p 0x1f7cd5a8c96940a49c4a4c34518828c2),(4,p 0xfb25ad45ca4a04a4e24418820c2),(2,p 0x64b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step25344 : Forces 16 158 17 [1,3,16,14,15,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step25345 : Forces 16 158 17 [1,3,0,14,15,10,12,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step26044 : Forces 16 158 18 [1,3,0,14,15,10,12,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d2816938a4984a4a34618830c2),(4,p 0xf9ec58d628c96940a49c4a4c34518828c2),(4,p 0x3e63165ca4a04a4e24418820c2),(2,p 0xc6304a521c318818c2)] ?_
  decide +kernel

theorem step26045 : Forces 16 158 18 [1,3,17,14,15,10,12,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step26046 : Forces 16 158 18 [1,3,0,14,15,10,12,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step26047 : Forces 16 158 18 [1,3,0,14,15,10,12,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 4 8 10 15 46 ?_
  decide +kernel

theorem step25346 : Forces 16 158 17 [1,3,0,14,15,10,12,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step26044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26046⟩, True.intro⟩, True.intro⟩, step26047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25347 : Forces 16 158 17 [1,3,0,14,15,10,12,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 11 15 29 ?_
  decide +kernel

theorem step23530 : Forces 16 158 16 [1,3,0,14,15,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25345⟩, True.intro⟩, step25346⟩, step25347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23531 : Forces 16 158 16 [1,3,0,14,0,10,12,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xfb65ad42d691e314824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step23532 : Forces 16 158 16 [1,3,0,14,0,10,12,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x7cf62c73145cb4a0524e25262239482c518828c2),(1333,p 0x6b185494a0314a1c318818c2)] ?_
  decide +kernel

theorem step23533 : Forces 16 158 16 [1,3,0,14,0,10,12,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step21635 : Forces 16 158 15 [1,3,0,14,0,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23529⟩, True.intro⟩, step23530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23531⟩, True.intro⟩, step23532⟩, step23533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21636 : Forces 16 158 15 [1,3,0,0,14,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x7df3d6a2e5a50292714930f34518828c2),(2,p 0x1b5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step21637 : Forces 16 158 15 [1,3,0,0,0,10,12,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step21638 : Forces 16 158 15 [1,3,0,0,0,10,12,9,0,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step21639 : Forces 16 158 15 [1,3,0,0,0,10,12,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a8d96940b49c524c44f34618830c2),(58,p 0x7ce5a8c96940a49c4a4c44f34518828c2),(174,p 0x7cd5a8c96940a49c4a4c44f34518828c2),(173,p 0x7cd5a8b96940a49c4a4c44f2c518828c2),(405,p 0x365ad45ca4a04a4e3cd24418820c2),(404,p 0x172d6a2a4a5034b1c318818c2),(87,p 0xb5ac4a522c91c318818c2),(144,p 0x16b5894a459218c6)] ?_
  decide +kernel

theorem step19606 : Forces 16 158 14 [1,3,0,0,0,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21634⟩, step21635⟩, step21636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21637⟩, True.intro⟩, step21638⟩, step21639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16239 : Forces 16 158 13 [1,3,0,0,0,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19606
  decide +kernel

theorem step16240 : Forces 16 158 13 [1,3,0,0,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7cf5a87ad231682e51cc4d134618830c2),(2,p 0xfb25ad42d692641cc34d24418820c2),(3,p 0x6d72d6a2239cc34b1c318818c2),(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step16241 : Forces 16 158 13 [1,3,0,0,0,10,0,9,0,8,12,0,6,5,2] [] Required := by
  refine priced 10002 [(556,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(277,p 0x1f398b18c51729282641cc3cd24418820c2),(278,p 0x1ac61525282239cc3491c318818c2),(833,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step16242 : Forces 16 158 13 [1,3,0,0,0,10,0,9,0,8,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xf9eb51b2d282e51cc44f34618830c2),(58,p 0xf9cb5192d282a49cc44f34518828c2),(174,p 0xf9ab5192d282a49cc44f34518828c2),(173,p 0xf9ab5172d282a49cc44f2c518828c2),(405,p 0xd96b51729282641cc3cd24418820c2),(404,p 0xb96b51525282239cc34b1c318818c2),(87,p 0x16b5894a439ce2c91c318818c2),(144,p 0x2d6b12948739c59218c6)] ?_
  decide +kernel

theorem step9985 : Forces 16 158 12 [1,3,0,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16236⟩, step16237⟩, step16238⟩, True.intro⟩, step16239⟩, True.intro⟩, step16240⟩, True.intro⟩, step16241⟩, step16242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4726 : Forces 16 158 11 [1,3,0,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9985
  decide +kernel

theorem step4727 : Forces 16 158 11 [1,3,0,0,0,0,10,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(156,p 0x3ef9cb5172d2814939544f2c518828c2),(625,p 0x3ef9ab5172d2814939344f2c518828c2),(313,p 0x3ec96b51729281293913cb24418820c2),(156,p 0x1b5cb5a8a92941134b1c318818c2),(156,p 0x6572d6a14948f3491c318818c2),(156,p 0x5ad625291a59218c6)] ?_
  decide +kernel

theorem step4728 : Forces 16 158 11 [1,3,0,0,0,0,0,9,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac79a59218c6)] ?_
  decide +kernel

theorem step4729 : Forces 16 158 11 [1,3,0,0,0,0,0,9,0,8,10,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3e7b163d8a2e5a505d344f2c518828c2),(769,p 0xc6304a523cd2c91c318818c2),(770,p 0x94a479a59218c6),(769,p 0x94a46962108)] ?_
  decide +kernel

theorem step4730 : Forces 16 158 11 [1,3,0,0,0,0,0,9,0,8,0,10,6,5,2] [] Required := by
  refine priced 10003 [(26,p 0x1f3d6a3e72505d54cf34618830c2),(25,p 0x1f3d6a36625055544f34618830c2),(52,p 0x1f3d6a36625055344f34518828c2),(25,p 0x1f3d6a325a5055344f34518828c2),(308,p 0x1f3d6a2e5a5055344f34518828c2),(77,p 0x1f3d6a2e5a5055344d2c518828c2),(461,p 0x192d6a2a525045134b24318818c2),(1000,p 0x172d6a2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step1785 : Forces 16 158 10 [1,3,0,0,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step4722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4723⟩, step4724⟩, step4725⟩, step4726⟩, step4727⟩, True.intro⟩, step4728⟩, True.intro⟩, step4729⟩, step4730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1786 : Forces 16 158 10 [1,3,0,0,0,0,0,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b2279a59218c6)] ?_
  decide +kernel

theorem step1787 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,8,9,0,6,5,2] [] Required := by
  refine priced 10004 [(412,p 0x7cf62c7b146575d54cf34618830c2),(310,p 0x7cf62c7b1465755344f2c518828c2),(412,p 0x63185513cd2c91c318818c2),(206,p 0x63184d13cd2c91c318818c2),(413,p 0x9a279a59218c6),(103,p 0x2689e6962108),(309,p 0x113c63182108),(103,p 0x44739c2108)] ?_
  decide +kernel

theorem step1788 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,8,0,9,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x3e7ad45d755344f34518828c2),(155,p 0x3e6ad45d755344f34518828c2),(56,p 0x3e5ad45d74d33cd2c418820c2),(84,p 0x3e5ad45d54d13cd24418820c2),(113,p 0x325ad45d54d13cb24418820c2),(84,p 0x325ad45d34d13cb24418820c2),(168,p 0x2e5ad455344f3cb24318818c2),(29,p 0x2e5ad45533cf34b24318818c2),(168,p 0x2e5ad45533cf34b1c318818c2),(225,p 0xb5acaa679e59218c6),(140,p 0xb5acaa679a59218c6),(56,p 0xb5ac9a679a59218c6),(590,p 0xb5ac9a279a59218c6)] ?_
  decide +kernel

theorem step831 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0xf9ec59d65755344f34518828c2),(1,p 0xf9ec5975d54d13cd24418820c2),(3,p 0x2a9a279a59218c6),(1,p 0x55344f34529418c6)] ?_
  decide +kernel

theorem step832 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,0,0,8,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x7df5d755344f34518828c2),(155,p 0x7db5d755344f34518828c2),(56,p 0x7d75d74d33cd2c418820c2),(84,p 0x7d75d54d13cd24418820c2),(113,p 0x6575d54d13cb24418820c2),(84,p 0x6575d34d13cb24418820c2),(168,p 0x5d755344f3cb24318818c2),(29,p 0x5d75533cf34b24318818c2),(168,p 0x5d75533cf34b1c318818c2),(225,p 0xbaaaa679e59218c6),(140,p 0xbaaaa679a59218c6),(56,p 0xbaa9a679a59218c6),(590,p 0xbaa9a279a59218c6)] ?_
  decide +kernel

theorem step41 : Forces 16 158 4 [1,0,3,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(282,p 0x1f7df7df6575d54cf1c831a3082),(41,p 0x1f7df7db65755344f18831a3082),(282,p 0x1f7df7d965755344d1883162882),(121,p 0x1f7df6d95d54d13cb1483122082),(121,p 0x1f7df6595d54d13cb1483122082),(121,p 0x1f7df6595d54d13cb1083122082),(121,p 0x1f7db65755344f3491083122082),(80,p 0x1f7d95d755344f34910830e1882),(323,p 0x1f7595d54d13cd14a50e1882)] ?_
  decide +kernel

theorem step42 : Forces 16 158 4 [1,0,0,3,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(204,p 0x1f7df7df6d75d544829079a3082),(51,p 0x1f7df7dd6575534472906962882),(357,p 0x1f7df7db6575534472906962882),(51,p 0x1f7df7db5d75533c72906962882),(34,p 0x1f7df6d95d55533c72905962882),(34,p 0x1f7df6575d54d33c62904922082),(119,p 0x1f7df6575d54d13c62904922082),(68,p 0x1f7df6575d54d13462904922082),(34,p 0x1f7dd6575d54d13462904922082),(153,p 0x1f7dd6575d54d13452904922082),(51,p 0xf9ed69755344f18c60a1082),(17,p 0x7cf6b452941ce70a1082),(715,p 0x3dce0a1082)] ?_
  decide +kernel

theorem step43 : Forces 16 158 4 [1,0,0,0,3,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(128,p 0x1f7df7df6d75d528c51e79a3082),(128,p 0x1f7df7df6d75d524c51e69a3082),(257,p 0x1f7df7db65755324c51e6962882),(128,p 0x1f7df7d95d755120c51a5962882),(256,p 0x1f7df7595d555120c51a5962882),(129,p 0x1f7db5d755344f18c51638e1882),(128,p 0x7df65755544f34631438e1882),(641,p 0x3dce0a1082)] ?_
  decide +kernel

theorem step44 : Forces 16 158 4 [1,0,0,0,0,3,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(180,p 0x1f7df7df6575ca39899e69a3082),(270,p 0x1f7df7dd65754a39889e69a3082),(91,p 0x1f7df7db65754a39889e69a3082),(450,p 0x1f7df6d95d54c939879a4922082),(270,p 0x1f7d95d74d33c739869238e1882),(406,p 0x3dce0a1082)] ?_
  decide +kernel

end Pure16L158
