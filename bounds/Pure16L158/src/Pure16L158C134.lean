import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8829 : Forces 16 158 12 [1,3,0,0,0,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8830 : Forces 16 158 12 [1,3,11,0,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step14677 : Forces 16 158 13 [1,3,0,11,0,0,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step14678 : Forces 16 158 13 [1,3,12,11,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14679 : Forces 16 158 13 [1,3,0,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20939 : Forces 16 158 15 [1,3,0,11,0,12,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20940 : Forces 16 158 15 [1,3,14,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20941 : Forces 16 158 15 [1,3,0,11,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c4a0c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step20942 : Forces 16 158 15 [1,3,0,11,0,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24715 : Forces 16 158 17 [1,3,0,11,0,12,10,0,6,14,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24716 : Forces 16 158 17 [1,3,16,11,0,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step25803 : Forces 16 158 18 [1,3,0,11,16,12,10,0,6,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25804 : Forces 16 158 18 [1,3,17,11,16,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25805 : Forces 16 158 18 [1,3,0,11,16,12,10,17,6,14,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25806 : Forces 16 158 18 [1,3,0,11,16,12,10,0,6,14,9,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 39 ?_
  decide +kernel

theorem step24717 : Forces 16 158 17 [1,3,0,11,16,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24718 : Forces 16 158 17 [1,3,0,11,0,12,10,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step24719 : Forces 16 158 17 [1,3,0,11,0,12,10,0,6,14,9,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step22860 : Forces 16 158 16 [1,3,0,11,0,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24716⟩, True.intro⟩, step24717⟩, True.intro⟩, True.intro⟩, step24718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20943 : Forces 16 158 15 [1,3,0,11,0,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22860
  decide +kernel

theorem step20944 : Forces 16 158 15 [1,3,0,11,0,12,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step18808 : Forces 16 158 14 [1,3,0,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20940⟩, True.intro⟩, step20941⟩, True.intro⟩, True.intro⟩, step20942⟩, True.intro⟩, step20943⟩, True.intro⟩, step20944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14680 : Forces 16 158 13 [1,3,0,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18808
  decide +kernel

theorem step14681 : Forces 16 158 13 [1,3,0,11,0,0,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec599314916a40b51caa639482c518828c2),(513,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(513,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step14682 : Forces 16 158 13 [1,3,0,11,0,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec58c62863125ca41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step14683 : Forces 16 158 13 [1,3,0,11,0,0,10,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8831 : Forces 16 158 12 [1,3,0,11,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14678⟩, True.intro⟩, step14679⟩, step14680⟩, True.intro⟩, step14681⟩, True.intro⟩, step14682⟩, True.intro⟩, step14683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14684 : Forces 16 158 13 [1,3,0,0,11,0,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14685 : Forces 16 158 13 [1,3,12,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14686 : Forces 16 158 13 [1,3,0,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d492e520e4c731439882c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20945 : Forces 16 158 15 [1,3,0,0,11,12,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step24720 : Forces 16 158 17 [1,3,14,0,11,12,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24721 : Forces 16 158 17 [1,3,14,16,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step24722 : Forces 16 158 17 [1,3,14,0,11,12,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step24723 : Forces 16 158 17 [1,3,14,0,11,12,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step24724 : Forces 16 158 17 [1,3,14,0,11,12,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 7 10 13 33 ?_
  decide +kernel

theorem step22861 : Forces 16 158 16 [1,3,14,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24722⟩, True.intro⟩, step24723⟩, True.intro⟩, step24724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20946 : Forces 16 158 15 [1,3,14,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22861
  decide +kernel

theorem step24725 : Forces 16 158 17 [1,3,0,14,11,12,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a34618830c2),(4,p 0x3e7b166cc524b948389418420a34518828c2),(4,p 0x1f318b2e5a9254941c420c24418820c2),(2,p 0x18c60a52842101c318818c2)] ?_
  decide +kernel

theorem step24726 : Forces 16 158 17 [1,3,16,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step24727 : Forces 16 158 17 [1,3,0,14,11,12,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step24728 : Forces 16 158 17 [1,3,0,14,11,12,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step24729 : Forces 16 158 17 [1,3,0,14,11,12,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 7 10 13 33 ?_
  decide +kernel

theorem step22862 : Forces 16 158 16 [1,3,0,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24727⟩, True.intro⟩, step24728⟩, True.intro⟩, step24729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20947 : Forces 16 158 15 [1,3,0,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22862
  decide +kernel

theorem step20948 : Forces 16 158 15 [1,3,0,0,11,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20949 : Forces 16 158 15 [1,3,0,0,11,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20950 : Forces 16 158 15 [1,3,0,0,11,12,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step18809 : Forces 16 158 14 [1,3,0,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20946⟩, step20947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20948⟩, True.intro⟩, step20949⟩, True.intro⟩, step20950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14687 : Forces 16 158 13 [1,3,0,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18809
  decide +kernel

theorem step14688 : Forces 16 158 13 [1,3,0,0,11,0,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14689 : Forces 16 158 13 [1,3,0,0,11,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 5002 [(207,p 0xf9ec58f6287b125cb41ca92628f34618830c2),(69,p 0xf9ec58d62863125cb41c990628f2c518828c2),(69,p 0xf9ec58d62863125ca41c98e628f2c518828c2),(172,p 0x631821080c63091c318818c2),(759,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step14690 : Forces 16 158 13 [1,3,0,0,11,0,10,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8832 : Forces 16 158 12 [1,3,0,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14685⟩, step14686⟩, True.intro⟩, step14687⟩, True.intro⟩, step14688⟩, True.intro⟩, step14689⟩, True.intro⟩, step14690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14691 : Forces 16 158 13 [1,3,0,0,0,11,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14692 : Forces 16 158 13 [1,3,12,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20951 : Forces 16 158 15 [1,3,0,12,0,11,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20952 : Forces 16 158 15 [1,3,14,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step24730 : Forces 16 158 17 [1,3,0,12,14,11,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a34618830c2),(4,p 0x3e7b166cc524b948389418420a34518828c2),(4,p 0x1f318b2e5a9254941c420c24418820c2),(2,p 0x18c60a52842101c318818c2)] ?_
  decide +kernel

theorem step24731 : Forces 16 158 17 [1,3,16,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x3e7b166cc524b948389418420a),(1,p 0x3e7b1664b524b948389418420a)] ?_
  decide +kernel

theorem step24732 : Forces 16 158 17 [1,3,0,12,14,11,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step24733 : Forces 16 158 17 [1,3,0,12,14,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step24734 : Forces 16 158 17 [1,3,0,12,14,11,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step22863 : Forces 16 158 16 [1,3,0,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24732⟩, True.intro⟩, step24733⟩, True.intro⟩, step24734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20953 : Forces 16 158 15 [1,3,0,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22863
  decide +kernel

theorem step20954 : Forces 16 158 15 [1,3,0,12,0,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24735 : Forces 16 158 17 [1,3,0,12,0,11,10,0,6,14,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24736 : Forces 16 158 17 [1,3,16,12,0,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step25807 : Forces 16 158 18 [1,3,0,12,16,11,10,0,6,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25808 : Forces 16 158 18 [1,3,17,12,16,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step25809 : Forces 16 158 18 [1,3,0,12,16,11,10,17,6,14,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25810 : Forces 16 158 18 [1,3,0,12,16,11,10,0,6,14,9,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 39 ?_
  decide +kernel

theorem step24737 : Forces 16 158 17 [1,3,0,12,16,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25811 : Forces 16 158 18 [1,3,0,12,0,11,10,16,6,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25812 : Forces 16 158 18 [1,3,17,12,0,11,10,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step25813 : Forces 16 158 18 [1,3,0,12,17,11,10,16,6,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step25814 : Forces 16 158 18 [1,3,0,12,0,11,10,16,6,14,9,17,8,5,2] [] Required := by
  refine collision 6 9 11 15 32 ?_
  decide +kernel

theorem step24738 : Forces 16 158 17 [1,3,0,12,0,11,10,16,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25812⟩, True.intro⟩, step25813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24739 : Forces 16 158 17 [1,3,0,12,0,11,10,0,6,14,9,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step22864 : Forces 16 158 16 [1,3,0,12,0,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24736⟩, True.intro⟩, step24737⟩, True.intro⟩, True.intro⟩, step24738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20955 : Forces 16 158 15 [1,3,0,12,0,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22864
  decide +kernel

theorem step20956 : Forces 16 158 15 [1,3,0,12,0,11,10,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18810 : Forces 16 158 14 [1,3,0,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20952⟩, True.intro⟩, step20953⟩, True.intro⟩, True.intro⟩, step20954⟩, True.intro⟩, step20955⟩, True.intro⟩, step20956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14693 : Forces 16 158 13 [1,3,0,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18810
  decide +kernel

theorem step20957 : Forces 16 158 15 [1,3,0,0,12,11,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20958 : Forces 16 158 15 [1,3,14,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x3e7b1664b524a92838941868a41852082902),(1667,p 0xc630a94a4894202108),(833,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step24740 : Forces 16 158 17 [1,3,0,14,12,11,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a34618830c2),(4,p 0x3e7b166cc524b948389418420a34518828c2),(4,p 0x1f318b2e5a9254941c420c24418820c2),(2,p 0x18c60a52842101c318818c2)] ?_
  decide +kernel

theorem step24741 : Forces 16 158 17 [1,3,16,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step24742 : Forces 16 158 17 [1,3,0,14,12,11,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step25815 : Forces 16 158 18 [1,3,0,14,12,11,10,0,6,16,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25816 : Forces 16 158 18 [1,3,17,14,12,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step25817 : Forces 16 158 18 [1,3,0,14,12,11,10,17,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step25818 : Forces 16 158 18 [1,3,0,14,12,11,10,0,6,16,9,17,8,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step24743 : Forces 16 158 17 [1,3,0,14,12,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24744 : Forces 16 158 17 [1,3,0,14,12,11,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 7 10 13 33 ?_
  decide +kernel

theorem step22865 : Forces 16 158 16 [1,3,0,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24742⟩, True.intro⟩, step24743⟩, True.intro⟩, step24744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20959 : Forces 16 158 15 [1,3,0,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22865
  decide +kernel

theorem step20960 : Forces 16 158 15 [1,3,0,0,12,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20961 : Forces 16 158 15 [1,3,0,0,12,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20962 : Forces 16 158 15 [1,3,0,0,12,11,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step18811 : Forces 16 158 14 [1,3,0,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20958⟩, step20959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20960⟩, True.intro⟩, step20961⟩, True.intro⟩, step20962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14694 : Forces 16 158 13 [1,3,0,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18811
  decide +kernel

theorem step14695 : Forces 16 158 13 [1,3,0,0,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14696 : Forces 16 158 13 [1,3,0,0,0,11,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step14697 : Forces 16 158 13 [1,3,0,0,0,11,10,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step8833 : Forces 16 158 12 [1,3,0,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step14691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14692⟩, step14693⟩, step14694⟩, True.intro⟩, True.intro⟩, step14695⟩, True.intro⟩, step14696⟩, True.intro⟩, step14697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8834 : Forces 16 158 12 [1,3,0,0,0,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a39344f2c518828c2),(477,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step8835 : Forces 16 158 12 [1,3,0,0,0,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x1f3d8b1ec50f624b9683954cf34618830c2),(357,p 0x1f3d8b1ac50c624b9683933cf2c518828c2),(357,p 0x318c10840f2c91c318818c2),(1429,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step8836 : Forces 16 158 12 [1,3,0,0,0,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4034 : Forces 16 158 11 [1,3,0,0,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step8829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8830⟩, step8831⟩, step8832⟩, step8833⟩, True.intro⟩, step8834⟩, True.intro⟩, step8835⟩, True.intro⟩, step8836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4035 : Forces 16 158 11 [1,3,0,0,0,0,0,10,6,0,9,0,8,5,2] [] Required := by
  refine priced 9996 [(90,p 0x3e7b167cf5246a905d74cf34618830c2),(91,p 0x3e7b166cc5245a9055344d2c518828c2),(724,p 0x3e7b1664b5245a9055344d2c518828c2),(90,p 0x3e7b1664b5245a905533cd2c518828c2),(46,p 0x318c2e52923cd2c91c318818c2),(633,p 0xa52879a59218c6)] ?_
  decide +kernel

theorem step4036 : Forces 16 158 11 [1,3,0,0,0,0,0,0,6,10,9,0,8,5,2] [] Required := by
  refine priced 10002 [(385,p 0x3e7b163d8a1ec4995d74d134618830c2),(192,p 0x3e7b163d8a18c4975d54cf34618830c2),(192,p 0x18c6133cd2c91c318818c2),(769,p 0x18c6113cd2c91c318818c2),(193,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step4037 : Forces 16 158 11 [1,3,0,0,0,0,0,0,6,0,9,10,8,5,2] [] Required := by
  refine priced 118 [(4,p 0xf98a4975d54cf34618830c2),(4,p 0xd98a49755344f34518828c2),(4,p 0xb96a4954d13cb24418820c2),(2,p 0x14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1578 : Forces 16 158 10 [1,3,0,0,0,0,0,0,6,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3ef9aa4975d544f34618830c2),(58,p 0x3ee98a49755344f34518828c2),(174,p 0x3ed98a49755344f34518828c2),(173,p 0x3ed96a49755344f2c518828c2),(405,p 0x36b96a4954d13cd24418820c2),(404,p 0x2eb94a49344f34b1c318818c2),(87,p 0xb94a5113cd2c91c318818c2),(144,p 0x17294a2279a59218c6)] ?_
  decide +kernel

theorem step800 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,6,0,0,0,5,2] [8] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46575d54cf34618830c2),(4,p 0x3efbe6ad465755344f34518828c2),(4,p 0x3efb25ad45d54d13cb24418820c2),(2,p 0xfb25ad64d13cd2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
