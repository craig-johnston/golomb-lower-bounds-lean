import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8789 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8790 : Forces 16 158 12 [1,3,11,0,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step14593 : Forces 16 158 13 [1,3,0,11,0,0,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step14594 : Forces 16 158 13 [1,3,12,11,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14595 : Forces 16 158 13 [1,3,0,11,12,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0xfbe6ad431692e520e4c831439882c518828c2),(953,p 0xfb25ad42d692a4a0e3c7314318824418820c2),(476,p 0x16b588420318c),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step14596 : Forces 16 158 13 [1,3,0,11,0,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0xfbe7ad43d692e5a0e290626394834618830c2),(9,p 0xfb25ad42d692a4a0e21061e314824418820c2),(1,p 0x7d92d6a16b49525071e314824418820c2),(1,p 0x32b96b508420294a1c318818c2),(6,p 0xb5ac294a)] ?_
  decide +kernel

theorem step14597 : Forces 16 158 13 [1,3,0,11,0,0,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0xfbe6ad4316916b40b59caa639482c518828c2),(953,p 0x3ec96b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step14598 : Forces 16 158 13 [1,3,0,11,0,0,9,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec58c62863125ca41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step14599 : Forces 16 158 13 [1,3,0,11,0,0,9,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x7cd5a862d254a41c99e39482c518828c2),(476,p 0x6cc5a85ad254a41c99e394824418820c2),(477,p 0x6cb5a85ad254941c79e314824418820c2)] ?_
  decide +kernel

theorem step8791 : Forces 16 158 12 [1,3,0,11,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14594⟩, True.intro⟩, step14595⟩, step14596⟩, True.intro⟩, step14597⟩, True.intro⟩, True.intro⟩, step14598⟩, step14599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14600 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14601 : Forces 16 158 13 [1,3,12,0,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20849 : Forces 16 158 15 [1,3,0,12,11,0,9,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step20850 : Forces 16 158 15 [1,3,14,12,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x7d92d6a16b49525071e398a),(1666,p 0xc96b588420398c)] ?_
  decide +kernel

theorem step20851 : Forces 16 158 15 [1,3,0,12,11,14,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step20852 : Forces 16 158 15 [1,3,0,12,11,0,9,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step20853 : Forces 16 158 15 [1,3,0,12,11,0,9,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62c6b1431892e520e4c731439882c518828c2),(2,p 0x10840631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step20854 : Forces 16 158 15 [1,3,0,12,11,0,9,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e4c831439882c518828c2),(417,p 0x192d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step18793 : Forces 16 158 14 [1,3,0,12,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20850⟩, True.intro⟩, True.intro⟩, step20851⟩, True.intro⟩, step20852⟩, True.intro⟩, True.intro⟩, step20853⟩, step20854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14602 : Forces 16 158 13 [1,3,0,12,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18793
  decide +kernel

theorem step14603 : Forces 16 158 13 [1,3,0,0,11,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10006 [(455,p 0xfbe7ad43d692e5a0e29061482913c618830c2),(454,p 0x7d92d6a16b495250710830d24418820c2),(455,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14604 : Forces 16 158 13 [1,3,0,0,11,0,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 5001 [(263,p 0xfbe6ad4316916b40b59c992628f2c518828c2),(88,p 0x7db316a16b48b5a0990628f2c518828c2),(263,p 0x3ec96b50b5a488e628b24418820c2),(88,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14605 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 5002 [(207,p 0xf9ec58f6287b125cb41ca92628f34618830c2),(69,p 0xf9ec58d62863125cb41c990628f2c518828c2),(69,p 0xf9ec58d62863125ca41c98e628f2c518828c2),(172,p 0x631821080c63091c318818c2),(759,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step14606 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x7cf5a87ad264b41ca9462913c718838c2),(1,p 0x7cd5a862d254a41c990628f2c518828c2),(2,p 0x64b5a85ad254941c78e628b24418820c2),(1,p 0x64b5a85ad254941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8792 : Forces 16 158 12 [1,3,0,0,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14601⟩, step14602⟩, True.intro⟩, step14603⟩, True.intro⟩, step14604⟩, True.intro⟩, True.intro⟩, step14605⟩, step14606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8793 : Forces 16 158 12 [1,3,0,0,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10008 [(165,p 0x1f7cf5a87ad264b41c5a0c5533c718838c2),(247,p 0x1f7cf5a87ad25cb41c520c4cf34618830c2),(576,p 0x1f64b5a85ad254941c420c3cd24418820c2),(370,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step8794 : Forces 16 158 12 [1,3,0,0,0,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x1f7cf5a86ad22d6816b39544f34618830c2),(58,p 0xfbe72d4316916b41344f34518828c2),(174,p 0xfbe6ad4316916b41344f34518828c2),(173,p 0xfbe6ad42d6916b41344f2c518828c2),(405,p 0x7db2d6a16b4913cd24418820c2),(404,p 0x36b96b50f34b1c318818c2),(87,p 0x16b58d2c91c318818c2),(144,p 0x2d6b1a59218c6)] ?_
  decide +kernel

theorem step8795 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(834,p 0x318c10840f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step8796 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 10002 [(294,p 0xf9eb50f5a4c96839554f3c618830c2),(441,p 0xc98b50b5a4a9283913cd24418820c2),(147,p 0xc98b50b5a4a92838f3cd24418820c2),(442,p 0xc96b50b5a4a92838f3cb24418820c2),(147,p 0x6962108)] ?_
  decide +kernel

theorem step4026 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8790⟩, step8791⟩, step8792⟩, step8793⟩, True.intro⟩, step8794⟩, True.intro⟩, True.intro⟩, step8795⟩, step8796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8797 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8798 : Forces 16 158 12 [1,3,11,0,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step14607 : Forces 16 158 13 [1,3,0,11,0,0,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step14608 : Forces 16 158 13 [1,3,12,11,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14609 : Forces 16 158 13 [1,3,0,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20855 : Forces 16 158 15 [1,3,0,11,0,12,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20856 : Forces 16 158 15 [1,3,14,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20857 : Forces 16 158 15 [1,3,0,11,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c4a0c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step20858 : Forces 16 158 15 [1,3,0,11,0,12,9,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24675 : Forces 16 158 17 [1,3,0,11,0,12,9,0,6,14,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24676 : Forces 16 158 17 [1,3,16,11,0,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step25779 : Forces 16 158 18 [1,3,0,11,16,12,9,0,6,14,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25780 : Forces 16 158 18 [1,3,17,11,16,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25781 : Forces 16 158 18 [1,3,0,11,16,12,9,17,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step25782 : Forces 16 158 18 [1,3,0,11,16,12,9,0,6,14,10,17,8,5,2] [] Required := by
  refine collision 8 11 11 14 30 ?_
  decide +kernel

theorem step24677 : Forces 16 158 17 [1,3,0,11,16,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25783 : Forces 16 158 18 [1,3,0,11,0,12,9,16,6,14,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25784 : Forces 16 158 18 [1,3,17,11,0,12,9,16,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step26118 : Forces 16 158 19 [1,3,0,11,17,12,9,16,6,14,10,0,8,5,2] [18] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631234618830c2),(4,p 0xf9ec58d628631234518828c2),(4,p 0x3e631624418820c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step26119 : Forces 16 158 19 [1,3,18,11,17,12,9,16,6,14,10,0,8,5,2] [] Required := by
  refine collision 2 5 7 11 46 ?_
  decide +kernel

theorem step26120 : Forces 16 158 19 [1,3,0,11,17,12,9,16,6,14,10,18,8,5,2] [] Required := by
  refine collision 6 9 11 14 31 ?_
  decide +kernel

theorem step25785 : Forces 16 158 18 [1,3,0,11,17,12,9,16,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step26118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25786 : Forces 16 158 18 [1,3,0,11,0,12,9,16,6,14,10,17,8,5,2] [] Required := by
  refine collision 8 11 11 14 30 ?_
  decide +kernel

theorem step24678 : Forces 16 158 17 [1,3,0,11,0,12,9,16,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25784⟩, True.intro⟩, step25785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24679 : Forces 16 158 17 [1,3,0,11,0,12,9,0,6,14,10,16,8,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step22852 : Forces 16 158 16 [1,3,0,11,0,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24676⟩, True.intro⟩, step24677⟩, True.intro⟩, True.intro⟩, step24678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20859 : Forces 16 158 15 [1,3,0,11,0,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22852
  decide +kernel

theorem step20860 : Forces 16 158 15 [1,3,0,11,0,12,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18794 : Forces 16 158 14 [1,3,0,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20856⟩, True.intro⟩, step20857⟩, True.intro⟩, True.intro⟩, step20858⟩, True.intro⟩, step20859⟩, True.intro⟩, step20860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14610 : Forces 16 158 13 [1,3,0,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18794
  decide +kernel

theorem step14611 : Forces 16 158 13 [1,3,0,11,0,0,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec599314916a40b51caa639482c518828c2),(513,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(513,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step14612 : Forces 16 158 13 [1,3,0,11,0,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec58c62863125ca41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step14613 : Forces 16 158 13 [1,3,0,11,0,0,9,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8799 : Forces 16 158 12 [1,3,0,11,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14608⟩, True.intro⟩, step14609⟩, step14610⟩, True.intro⟩, step14611⟩, True.intro⟩, step14612⟩, True.intro⟩, step14613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14614 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14615 : Forces 16 158 13 [1,3,12,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14616 : Forces 16 158 13 [1,3,0,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20861 : Forces 16 158 15 [1,3,0,0,11,12,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20862 : Forces 16 158 15 [1,3,14,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20863 : Forces 16 158 15 [1,3,0,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20864 : Forces 16 158 15 [1,3,0,0,11,12,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step20865 : Forces 16 158 15 [1,3,0,0,11,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step20866 : Forces 16 158 15 [1,3,0,0,11,12,9,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 13 32 ?_
  decide +kernel

theorem step18795 : Forces 16 158 14 [1,3,0,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20862⟩, step20863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20864⟩, True.intro⟩, step20865⟩, True.intro⟩, step20866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14617 : Forces 16 158 13 [1,3,0,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18795
  decide +kernel

theorem step14618 : Forces 16 158 13 [1,3,0,0,11,0,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20867 : Forces 16 158 15 [1,3,0,0,11,0,9,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20868 : Forces 16 158 15 [1,3,14,0,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step24680 : Forces 16 158 17 [1,3,0,14,11,0,9,0,6,12,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step24681 : Forces 16 158 17 [1,3,16,14,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62c6b1431892e520e4c73143988),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step24682 : Forces 16 158 17 [1,3,0,14,11,16,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step24683 : Forces 16 158 17 [1,3,0,14,11,0,9,16,6,12,10,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step24684 : Forces 16 158 17 [1,3,0,14,11,0,9,0,6,12,10,16,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e549314398834618830c2),(4,p 0x2e520e4c8314398834518828c2),(4,p 0x15250722398a24418820c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step22853 : Forces 16 158 16 [1,3,0,14,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24681⟩, True.intro⟩, True.intro⟩, step24682⟩, True.intro⟩, step24683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20869 : Forces 16 158 15 [1,3,0,14,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22853
  decide +kernel

theorem step20870 : Forces 16 158 15 [1,3,0,0,11,14,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step20871 : Forces 16 158 15 [1,3,0,0,11,0,9,14,6,12,10,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3d8b1ac50c624990628f2c518828c2),(769,p 0xd63078c628b1c318818c2),(770,p 0x18c61218c6)] ?_
  decide +kernel

theorem step20872 : Forces 16 158 15 [1,3,0,0,11,0,9,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step18796 : Forces 16 158 14 [1,3,0,0,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20868⟩, step20869⟩, True.intro⟩, step20870⟩, True.intro⟩, step20871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14619 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18796
  decide +kernel

theorem step14620 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8800 : Forces 16 158 12 [1,3,0,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14615⟩, step14616⟩, True.intro⟩, step14617⟩, True.intro⟩, step14618⟩, True.intro⟩, step14619⟩, True.intro⟩, step14620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14621 : Forces 16 158 13 [1,3,0,0,0,11,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14622 : Forces 16 158 13 [1,3,12,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20873 : Forces 16 158 15 [1,3,0,12,0,11,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20874 : Forces 16 158 15 [1,3,14,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step24685 : Forces 16 158 17 [1,3,0,12,14,11,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a34618830c2),(4,p 0x3e7b166cc524b948389418420a34518828c2),(4,p 0x1f318b2e5a9254941c420c24418820c2),(2,p 0x18c60a52842101c318818c2)] ?_
  decide +kernel

theorem step24686 : Forces 16 158 17 [1,3,16,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step24687 : Forces 16 158 17 [1,3,0,12,14,11,9,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step24688 : Forces 16 158 17 [1,3,0,12,14,11,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step24689 : Forces 16 158 17 [1,3,0,12,14,11,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 4 7 10 13 34 ?_
  decide +kernel

theorem step22854 : Forces 16 158 16 [1,3,0,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24687⟩, True.intro⟩, step24688⟩, True.intro⟩, step24689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20875 : Forces 16 158 15 [1,3,0,12,14,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22854
  decide +kernel

theorem step20876 : Forces 16 158 15 [1,3,0,12,0,11,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step20877 : Forces 16 158 15 [1,3,0,12,0,11,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step20878 : Forces 16 158 15 [1,3,0,12,0,11,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18797 : Forces 16 158 14 [1,3,0,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20874⟩, True.intro⟩, step20875⟩, True.intro⟩, True.intro⟩, step20876⟩, True.intro⟩, step20877⟩, True.intro⟩, step20878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14623 : Forces 16 158 13 [1,3,0,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18797
  decide +kernel

theorem step20879 : Forces 16 158 15 [1,3,0,0,12,11,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20880 : Forces 16 158 15 [1,3,14,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20881 : Forces 16 158 15 [1,3,0,14,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20882 : Forces 16 158 15 [1,3,0,0,12,11,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step20883 : Forces 16 158 15 [1,3,0,0,12,11,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step20884 : Forces 16 158 15 [1,3,0,0,12,11,9,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 13 32 ?_
  decide +kernel

theorem step18798 : Forces 16 158 14 [1,3,0,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20880⟩, step20881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20882⟩, True.intro⟩, step20883⟩, True.intro⟩, step20884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14624 : Forces 16 158 13 [1,3,0,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18798
  decide +kernel

theorem step14625 : Forces 16 158 13 [1,3,0,0,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14626 : Forces 16 158 13 [1,3,0,0,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14627 : Forces 16 158 13 [1,3,0,0,0,11,9,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step8801 : Forces 16 158 12 [1,3,0,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14622⟩, step14623⟩, step14624⟩, True.intro⟩, True.intro⟩, step14625⟩, True.intro⟩, step14626⟩, True.intro⟩, step14627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8802 : Forces 16 158 12 [1,3,0,0,0,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a39344f2c518828c2),(477,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step8803 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x1f3d8b1ec50f624b9683954cf34618830c2),(357,p 0x1f3d8b1ac50c624b9683933cf2c518828c2),(357,p 0x318c10840f2c91c318818c2),(1429,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step8804 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4027 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step8797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8798⟩, step8799⟩, step8800⟩, step8801⟩, True.intro⟩, step8802⟩, True.intro⟩, step8803⟩, True.intro⟩, step8804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4028 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x1f7cd524b96839544f34618830c2),(58,p 0x1f74c524b94839344f34518828c2),(174,p 0x1f6cc524b94839344f34518828c2),(173,p 0x1f6cb524b94839344f2c518828c2),(405,p 0x1b5cb524a9283913cd24418820c2),(404,p 0x175ca524990838f34b1c318818c2),(87,p 0x17294a10840d2c91c318818c2),(144,p 0x2e529421081a59218c6)] ?_
  decide +kernel

theorem step1575 : Forces 16 158 10 [1,3,0,0,0,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 7 9 12 15 15 ?_
  decide +kernel

theorem step1576 : Forces 16 158 10 [1,3,0,0,0,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 8 10 12 15 15 ?_
  decide +kernel

theorem step4029 : Forces 16 158 11 [1,3,0,0,0,0,0,0,6,0,9,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4975d54cf34618830c2),(4,p 0x7cf62cd98a49755344f34518828c2),(4,p 0x7cc62cb96a4954d13cb24418820c2),(2,p 0x318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step4030 : Forces 16 158 11 [1,3,10,0,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step8805 : Forces 16 158 12 [1,3,0,10,0,0,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baeaa6394834618830c2),(4,p 0x3e7b166cc524baa9a2394834518828c2),(4,p 0x3e63165cb524aa689e294824418820c2),(2,p 0x6318294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step8806 : Forces 16 158 12 [1,3,11,10,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8807 : Forces 16 158 12 [1,3,0,10,11,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(882,p 0x1f3d8b3662925d54c8314398834518828c2),(294,p 0x18c61729492689e318a24318818c2),(295,p 0xa52889e318c)] ?_
  decide +kernel

theorem step14628 : Forces 16 158 13 [1,3,0,10,0,11,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14629 : Forces 16 158 13 [1,3,12,10,0,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14630 : Forces 16 158 13 [1,3,0,10,12,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0xf9ec59f31492eb94730939439c834618830c2),(217,p 0xf9ec59b31492ea92730839439c834618830c2),(218,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20885 : Forces 16 158 15 [1,3,0,10,0,11,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20886 : Forces 16 158 15 [1,3,14,10,0,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20887 : Forces 16 158 15 [1,3,0,10,14,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c4a0c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step20888 : Forces 16 158 15 [1,3,0,10,0,11,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step20889 : Forces 16 158 15 [1,3,0,10,0,11,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step20890 : Forces 16 158 15 [1,3,0,10,0,11,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step18799 : Forces 16 158 14 [1,3,0,10,0,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20886⟩, True.intro⟩, step20887⟩, True.intro⟩, True.intro⟩, step20888⟩, True.intro⟩, step20889⟩, True.intro⟩, step20890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14631 : Forces 16 158 13 [1,3,0,10,0,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18799
  decide +kernel

theorem step14632 : Forces 16 158 13 [1,3,0,10,0,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d4916a41524e61e31482c518828c2),(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step14633 : Forces 16 158 13 [1,3,0,10,0,11,0,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0xf9ec58f6286b125d728e622394834618830c2),(208,p 0x3663165531ce61a314824418820c2),(209,p 0x3663165531ce61a294824418820c2),(416,p 0x44739c294a),(417,p 0x39ce)] ?_
  decide +kernel

theorem step14634 : Forces 16 158 13 [1,3,0,10,0,11,0,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8808 : Forces 16 158 12 [1,3,0,10,0,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14629⟩, True.intro⟩, step14630⟩, True.intro⟩, step14631⟩, step14632⟩, True.intro⟩, step14633⟩, True.intro⟩, step14634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8809 : Forces 16 158 12 [1,3,0,10,0,0,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step8810 : Forces 16 158 12 [1,3,0,10,0,0,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(111,p 0x1f3d8b3e6a9231482eba6414834618830c2),(111,p 0x1f3d8b3662922d482eaa6394834618830c2),(111,p 0x1f3d8b3262922d482e9a239482c518828c2),(667,p 0x1f3d8b325a922d482a99e31482c518828c2),(333,p 0x14a50f34529418c6)] ?_
  decide +kernel

theorem step8811 : Forces 16 158 12 [1,3,0,10,0,0,0,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3d8b1ac50c624baa99e39482c518828c2),(2,p 0x44f34529418c6)] ?_
  decide +kernel

theorem step8812 : Forces 16 158 12 [1,3,0,10,0,0,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baeaa6394834618830c2),(4,p 0x6cc524baa9a2394834518828c2),(4,p 0x5cb524aa689e294824418820c2),(2,p 0x294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step4031 : Forces 16 158 11 [1,3,0,10,0,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step8805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8806⟩, True.intro⟩, step8807⟩, step8808⟩, step8809⟩, step8810⟩, True.intro⟩, step8811⟩, True.intro⟩, step8812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
