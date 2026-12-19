import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8813 : Forces 16 158 12 [1,3,0,0,10,0,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step8814 : Forces 16 158 12 [1,3,11,0,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8815 : Forces 16 158 12 [1,3,0,11,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(882,p 0x1f3d8b3662925d54c8314398834518828c2),(294,p 0x18c61729492689e318a24318818c2),(295,p 0xa52889e318c)] ?_
  decide +kernel

theorem step14635 : Forces 16 158 13 [1,3,0,0,10,11,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14636 : Forces 16 158 13 [1,3,12,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14637 : Forces 16 158 13 [1,3,0,12,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20891 : Forces 16 158 15 [1,3,0,0,10,11,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20892 : Forces 16 158 15 [1,3,14,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20893 : Forces 16 158 15 [1,3,0,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20894 : Forces 16 158 15 [1,3,0,0,10,11,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20895 : Forces 16 158 15 [1,3,0,0,10,11,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step20896 : Forces 16 158 15 [1,3,0,0,10,11,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step18800 : Forces 16 158 14 [1,3,0,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20892⟩, step20893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20894⟩, True.intro⟩, step20895⟩, True.intro⟩, step20896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14638 : Forces 16 158 13 [1,3,0,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18800
  decide +kernel

theorem step14639 : Forces 16 158 13 [1,3,0,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(247,p 0xf9ec59f354916a41728e612728f34618830c2),(123,p 0xf9ec59b314916a41728e612728f34618830c2),(556,p 0xf9ec5992d4916a41524e610728d2c518828c2),(185,p 0x18c61529490e73891c318818c2)] ?_
  decide +kernel

theorem step14640 : Forces 16 158 13 [1,3,0,0,10,11,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step14641 : Forces 16 158 13 [1,3,0,0,10,11,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step8816 : Forces 16 158 12 [1,3,0,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14636⟩, step14637⟩, True.intro⟩, True.intro⟩, step14638⟩, step14639⟩, True.intro⟩, step14640⟩, True.intro⟩, step14641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14642 : Forces 16 158 13 [1,3,0,0,10,0,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14643 : Forces 16 158 13 [1,3,12,0,10,0,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14644 : Forces 16 158 13 [1,3,0,12,10,0,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20897 : Forces 16 158 15 [1,3,0,0,10,12,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20898 : Forces 16 158 15 [1,3,14,0,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x3e7b1664b524a92838941868a41852082902),(1667,p 0xc630a94a4894202108),(833,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step20899 : Forces 16 158 15 [1,3,0,14,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20900 : Forces 16 158 15 [1,3,0,0,10,12,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20901 : Forces 16 158 15 [1,3,0,0,10,12,11,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step20902 : Forces 16 158 15 [1,3,0,0,10,12,11,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step18801 : Forces 16 158 14 [1,3,0,0,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20898⟩, step20899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20900⟩, True.intro⟩, step20901⟩, True.intro⟩, step20902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14645 : Forces 16 158 13 [1,3,0,0,10,12,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18801
  decide +kernel

theorem step14646 : Forces 16 158 13 [1,3,0,0,10,0,11,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14647 : Forces 16 158 13 [1,3,0,0,10,0,11,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 5002 [(207,p 0xf9ec58f6287b125cb41ca92628f34618830c2),(69,p 0xf9ec58d62863125cb41c990628f2c518828c2),(69,p 0xf9ec58d62863125ca41c98e628f2c518828c2),(172,p 0x631821080c63091c318818c2),(759,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step14648 : Forces 16 158 13 [1,3,0,0,10,0,11,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8817 : Forces 16 158 12 [1,3,0,0,10,0,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14643⟩, step14644⟩, True.intro⟩, step14645⟩, True.intro⟩, step14646⟩, True.intro⟩, step14647⟩, True.intro⟩, step14648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8818 : Forces 16 158 12 [1,3,0,0,10,0,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9996 [(79,p 0x1f3d8b3e729231482ea92628f34618830c2),(159,p 0x1f3d8b3e62922d482ea92628f34618830c2),(714,p 0x1f3d8b325a922d482a990628d2c518828c2),(238,p 0x18c61729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step8819 : Forces 16 158 12 [1,3,0,0,10,0,0,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 10004 [(593,p 0x1f3d8b1ec50d624baea92628f34618830c2),(148,p 0xf9cc58c628baa88e628d2c518828c2),(296,p 0xc6309a268c628b1c318818c2),(222,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step8820 : Forces 16 158 12 [1,3,0,0,10,0,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step4032 : Forces 16 158 11 [1,3,0,0,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step8813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8814⟩, step8815⟩, True.intro⟩, step8816⟩, step8817⟩, step8818⟩, True.intro⟩, step8819⟩, True.intro⟩, step8820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8821 : Forces 16 158 12 [1,3,0,0,0,10,0,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8822 : Forces 16 158 12 [1,3,11,0,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step14649 : Forces 16 158 13 [1,3,0,11,0,10,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14650 : Forces 16 158 13 [1,3,12,11,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14651 : Forces 16 158 13 [1,3,0,11,12,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0xf9ec59f31492eb94730939439c834618830c2),(217,p 0xf9ec59b31492ea92730839439c834618830c2),(218,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20903 : Forces 16 158 15 [1,3,0,11,0,10,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20904 : Forces 16 158 15 [1,3,14,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step24690 : Forces 16 158 17 [1,3,0,11,14,10,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a34618830c2),(4,p 0x3e7b166cc524b948389418420a34518828c2),(4,p 0x1f318b2e5a9254941c420c24418820c2),(2,p 0x18c60a52842101c318818c2)] ?_
  decide +kernel

theorem step24691 : Forces 16 158 17 [1,3,16,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9995 [(208,p 0x7cf62cf9ea4992d0716830a4144a08),(209,p 0x3e7b166cc524b948389418420a),(416,p 0x3e7b1664c524b948389418420a)] ?_
  decide +kernel

theorem step24692 : Forces 16 158 17 [1,3,0,11,14,10,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step24693 : Forces 16 158 17 [1,3,0,11,14,10,12,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step24694 : Forces 16 158 17 [1,3,0,11,14,10,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step22855 : Forces 16 158 16 [1,3,0,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24692⟩, True.intro⟩, step24693⟩, True.intro⟩, step24694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20905 : Forces 16 158 15 [1,3,0,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22855
  decide +kernel

theorem step20906 : Forces 16 158 15 [1,3,0,11,0,10,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24695 : Forces 16 158 17 [1,3,0,11,0,10,12,0,6,14,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24696 : Forces 16 158 17 [1,3,16,11,0,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step25787 : Forces 16 158 18 [1,3,0,11,16,10,12,0,6,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25788 : Forces 16 158 18 [1,3,17,11,16,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25789 : Forces 16 158 18 [1,3,0,11,16,10,12,17,6,14,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25790 : Forces 16 158 18 [1,3,0,11,16,10,12,0,6,14,9,17,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step24697 : Forces 16 158 17 [1,3,0,11,16,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24698 : Forces 16 158 17 [1,3,0,11,0,10,12,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step24699 : Forces 16 158 17 [1,3,0,11,0,10,12,0,6,14,9,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step22856 : Forces 16 158 16 [1,3,0,11,0,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24696⟩, True.intro⟩, step24697⟩, True.intro⟩, True.intro⟩, step24698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20907 : Forces 16 158 15 [1,3,0,11,0,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22856
  decide +kernel

theorem step20908 : Forces 16 158 15 [1,3,0,11,0,10,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step18802 : Forces 16 158 14 [1,3,0,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20904⟩, True.intro⟩, step20905⟩, True.intro⟩, True.intro⟩, step20906⟩, True.intro⟩, step20907⟩, True.intro⟩, step20908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14652 : Forces 16 158 13 [1,3,0,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18802
  decide +kernel

theorem step20909 : Forces 16 158 15 [1,3,0,11,0,10,0,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step20910 : Forces 16 158 15 [1,3,14,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step24700 : Forces 16 158 17 [1,3,0,11,14,10,0,12,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b520b94730939439c834618830c2),(4,p 0x7cf62cd98a48b520a92730839439c834518828c2),(4,p 0x3e63165cb52452904c839839ca24418820c2),(2,p 0x18c60a52839ce1c318818c2)] ?_
  decide +kernel

theorem step24701 : Forces 16 158 17 [1,3,16,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(333,p 0x7cf62cf9aa48b520a92730939439c8),(667,p 0x3e7b165cb52452904c839839ca),(2333,p 0xa52839ce)] ?_
  decide +kernel

theorem step24702 : Forces 16 158 17 [1,3,0,11,14,10,16,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(667,p 0x7cf62cc96a48b520528e2c518828c2),(666,p 0x3e6b165cb524529024418820c2)] ?_
  decide +kernel

theorem step24703 : Forces 16 158 17 [1,3,0,11,14,10,0,12,6,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step24704 : Forces 16 158 17 [1,3,0,11,14,10,0,12,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step22857 : Forces 16 158 16 [1,3,0,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24702⟩, True.intro⟩, True.intro⟩, step24703⟩, True.intro⟩, step24704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20911 : Forces 16 158 15 [1,3,0,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22857
  decide +kernel

theorem step20912 : Forces 16 158 15 [1,3,0,11,0,10,14,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step20913 : Forces 16 158 15 [1,3,0,11,0,10,0,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 9998 [(227,p 0x7cf62c7b143d8918c4172ce626414834618830c2),(682,p 0x1f3d8b18c51524e61e31482c518828c2),(1136,p 0xe738529418c6)] ?_
  decide +kernel

theorem step20914 : Forces 16 158 15 [1,3,0,11,0,10,0,12,6,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step18803 : Forces 16 158 14 [1,3,0,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20910⟩, True.intro⟩, step20911⟩, True.intro⟩, step20912⟩, True.intro⟩, True.intro⟩, step20913⟩, True.intro⟩, step20914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14653 : Forces 16 158 13 [1,3,0,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18803
  decide +kernel

theorem step14654 : Forces 16 158 13 [1,3,0,11,0,10,0,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xf9ec58f6286b125d728e626394834618830c2),(666,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step14655 : Forces 16 158 13 [1,3,0,11,0,10,0,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8823 : Forces 16 158 12 [1,3,0,11,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14650⟩, True.intro⟩, step14651⟩, True.intro⟩, step14652⟩, step14653⟩, True.intro⟩, step14654⟩, True.intro⟩, step14655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14656 : Forces 16 158 13 [1,3,0,0,11,10,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14657 : Forces 16 158 13 [1,3,12,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14658 : Forces 16 158 13 [1,3,0,12,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20915 : Forces 16 158 15 [1,3,0,0,11,10,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20916 : Forces 16 158 15 [1,3,14,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x3e7b1664b524a92838941868a41852082902),(1667,p 0xc630a94a4894202108),(833,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step20917 : Forces 16 158 15 [1,3,0,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20918 : Forces 16 158 15 [1,3,0,0,11,10,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20919 : Forces 16 158 15 [1,3,0,0,11,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step20920 : Forces 16 158 15 [1,3,0,0,11,10,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step18804 : Forces 16 158 14 [1,3,0,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20916⟩, step20917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20918⟩, True.intro⟩, step20919⟩, True.intro⟩, step20920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14659 : Forces 16 158 13 [1,3,0,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18804
  decide +kernel

theorem step20921 : Forces 16 158 15 [1,3,0,0,11,10,0,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e612728f34618830c2),(4,p 0xf9ec59b314916a41524e610728f34518828c2),(4,p 0xf98c5972d4914a41320e60e728b24418820c2),(2,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step20922 : Forces 16 158 15 [1,3,14,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step20923 : Forces 16 158 15 [1,3,0,14,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step20924 : Forces 16 158 15 [1,3,0,0,11,10,14,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20925 : Forces 16 158 15 [1,3,0,0,11,10,0,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3e7b163d8a18c49728e612728f34618830c2),(370,p 0x318c0e73891c318818c2)] ?_
  decide +kernel

theorem step20926 : Forces 16 158 15 [1,3,0,0,11,10,0,12,6,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e612728f34618830c2),(4,p 0x1b314916a41524e610728f34518828c2),(4,p 0x172d4914a41320e60e728b24418820c2),(2,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step18805 : Forces 16 158 14 [1,3,0,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20922⟩, step20923⟩, True.intro⟩, True.intro⟩, step20924⟩, True.intro⟩, True.intro⟩, step20925⟩, True.intro⟩, step20926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14660 : Forces 16 158 13 [1,3,0,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18805
  decide +kernel

theorem step14661 : Forces 16 158 13 [1,3,0,0,11,10,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step14662 : Forces 16 158 13 [1,3,0,0,11,10,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step8824 : Forces 16 158 12 [1,3,0,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14657⟩, step14658⟩, True.intro⟩, True.intro⟩, step14659⟩, step14660⟩, True.intro⟩, step14661⟩, True.intro⟩, step14662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14663 : Forces 16 158 13 [1,3,0,0,0,10,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14664 : Forces 16 158 13 [1,3,12,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20927 : Forces 16 158 15 [1,3,0,12,0,10,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20928 : Forces 16 158 15 [1,3,14,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step24705 : Forces 16 158 17 [1,3,0,12,14,10,11,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a34618830c2),(4,p 0x3e7b166cc524b948389418420a34518828c2),(4,p 0x1f318b2e5a9254941c420c24418820c2),(2,p 0x18c60a52842101c318818c2)] ?_
  decide +kernel

theorem step24706 : Forces 16 158 17 [1,3,16,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x3e7b166cc524b948389418420a),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step24707 : Forces 16 158 17 [1,3,0,12,14,10,11,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(667,p 0x7cf62cc96a48b520528e2c518828c2),(666,p 0x3e6b165cb524529024418820c2)] ?_
  decide +kernel

theorem step25791 : Forces 16 158 18 [1,3,0,12,14,10,11,0,6,16,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25792 : Forces 16 158 18 [1,3,17,12,14,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step26121 : Forces 16 158 19 [1,3,0,12,14,10,11,17,6,16,9,0,8,5,2] [18] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631234618830c2),(4,p 0xf9ec58d628631234518828c2),(4,p 0x3e631624418820c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step26122 : Forces 16 158 19 [1,3,18,12,14,10,11,17,6,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step26123 : Forces 16 158 19 [1,3,0,12,14,10,11,17,6,16,9,18,8,5,2] [] Required := by
  refine collision 8 11 11 14 31 ?_
  decide +kernel

theorem step25793 : Forces 16 158 18 [1,3,0,12,14,10,11,17,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step26121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25794 : Forces 16 158 18 [1,3,0,12,14,10,11,0,6,16,9,17,8,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step24708 : Forces 16 158 17 [1,3,0,12,14,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24709 : Forces 16 158 17 [1,3,0,12,14,10,11,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step22858 : Forces 16 158 16 [1,3,0,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24707⟩, True.intro⟩, step24708⟩, True.intro⟩, step24709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20929 : Forces 16 158 15 [1,3,0,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22858
  decide +kernel

theorem step20930 : Forces 16 158 15 [1,3,0,12,0,10,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24710 : Forces 16 158 17 [1,3,0,12,0,10,11,0,6,14,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24711 : Forces 16 158 17 [1,3,16,12,0,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step25795 : Forces 16 158 18 [1,3,0,12,16,10,11,0,6,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25796 : Forces 16 158 18 [1,3,17,12,16,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step25797 : Forces 16 158 18 [1,3,0,12,16,10,11,17,6,14,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25798 : Forces 16 158 18 [1,3,0,12,16,10,11,0,6,14,9,17,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step24712 : Forces 16 158 17 [1,3,0,12,16,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25799 : Forces 16 158 18 [1,3,0,12,0,10,11,16,6,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25800 : Forces 16 158 18 [1,3,17,12,0,10,11,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step25801 : Forces 16 158 18 [1,3,0,12,17,10,11,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step25802 : Forces 16 158 18 [1,3,0,12,0,10,11,16,6,14,9,17,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x26394834618830c2),(4,p 0x22394834518828c2),(4,p 0x1e294824418820c2),(2,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step24713 : Forces 16 158 17 [1,3,0,12,0,10,11,16,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25800⟩, True.intro⟩, step25801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24714 : Forces 16 158 17 [1,3,0,12,0,10,11,0,6,14,9,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step22859 : Forces 16 158 16 [1,3,0,12,0,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24711⟩, True.intro⟩, step24712⟩, True.intro⟩, True.intro⟩, step24713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20931 : Forces 16 158 15 [1,3,0,12,0,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22859
  decide +kernel

theorem step20932 : Forces 16 158 15 [1,3,0,12,0,10,11,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18806 : Forces 16 158 14 [1,3,0,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20928⟩, True.intro⟩, step20929⟩, True.intro⟩, True.intro⟩, step20930⟩, True.intro⟩, step20931⟩, True.intro⟩, step20932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14665 : Forces 16 158 13 [1,3,0,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18806
  decide +kernel

theorem step20933 : Forces 16 158 15 [1,3,0,0,12,10,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20934 : Forces 16 158 15 [1,3,14,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x3e7b1664b524a92838941868a41852082902),(1667,p 0xc630a94a4894202108),(833,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step20935 : Forces 16 158 15 [1,3,0,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20936 : Forces 16 158 15 [1,3,0,0,12,10,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20937 : Forces 16 158 15 [1,3,0,0,12,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step20938 : Forces 16 158 15 [1,3,0,0,12,10,11,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step18807 : Forces 16 158 14 [1,3,0,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20934⟩, step20935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20936⟩, True.intro⟩, step20937⟩, True.intro⟩, step20938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14666 : Forces 16 158 13 [1,3,0,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18807
  decide +kernel

theorem step14667 : Forces 16 158 13 [1,3,0,0,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14668 : Forces 16 158 13 [1,3,0,0,0,10,11,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step14669 : Forces 16 158 13 [1,3,0,0,0,10,11,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step8825 : Forces 16 158 12 [1,3,0,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14664⟩, step14665⟩, step14666⟩, True.intro⟩, True.intro⟩, step14667⟩, True.intro⟩, step14668⟩, True.intro⟩, step14669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14670 : Forces 16 158 13 [1,3,0,0,0,10,0,11,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step14671 : Forces 16 158 13 [1,3,12,0,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14672 : Forces 16 158 13 [1,3,0,12,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d4916a41524e61e31482c518828c2),(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step14673 : Forces 16 158 13 [1,3,0,0,12,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(233,p 0xf9ec59f354918a41728e612729134618830c2),(697,p 0xf9ec5992d4916a41524e610728d2c518828c2),(233,p 0x18c61529490e73891c318818c2),(232,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step14674 : Forces 16 158 13 [1,3,0,0,0,10,12,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14675 : Forces 16 158 13 [1,3,0,0,0,10,0,11,6,12,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step14676 : Forces 16 158 13 [1,3,0,0,0,10,0,11,6,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step8826 : Forces 16 158 12 [1,3,0,0,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14671⟩, step14672⟩, step14673⟩, True.intro⟩, step14674⟩, True.intro⟩, True.intro⟩, step14675⟩, True.intro⟩, step14676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8827 : Forces 16 158 12 [1,3,0,0,0,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(37,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(113,p 0x1f3d8b1ec50f624cae51cc4cf34618830c2),(412,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(112,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(487,p 0xc63099e39cc2c91c318818c2),(150,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step8828 : Forces 16 158 12 [1,3,0,0,0,10,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4033 : Forces 16 158 11 [1,3,0,0,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step8821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8822⟩, step8823⟩, step8824⟩, True.intro⟩, step8825⟩, step8826⟩, True.intro⟩, step8827⟩, True.intro⟩, step8828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
