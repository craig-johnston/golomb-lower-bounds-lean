import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7439 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7440 : Forces 16 158 12 [1,3,11,0,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step13034 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step13035 : Forces 16 158 13 [1,3,12,11,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13036 : Forces 16 158 13 [1,3,0,11,12,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17916 : Forces 16 158 14 [1,3,0,11,0,12,6,0,8,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step17917 : Forces 16 158 14 [1,3,13,11,0,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17918 : Forces 16 158 14 [1,3,0,11,13,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17919 : Forces 16 158 14 [1,3,0,11,0,12,6,13,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step22294 : Forces 16 158 16 [1,3,0,11,0,12,6,0,8,13,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22295 : Forces 16 158 16 [1,3,15,11,0,12,6,0,8,13,10,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step22296 : Forces 16 158 16 [1,3,0,11,15,12,6,0,8,13,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22297 : Forces 16 158 16 [1,3,0,11,0,12,6,15,8,13,10,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step22298 : Forces 16 158 16 [1,3,0,11,0,12,6,0,8,13,10,15,9,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step20192 : Forces 16 158 15 [1,3,0,11,0,12,6,0,8,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22295⟩, True.intro⟩, step22296⟩, True.intro⟩, True.intro⟩, step22297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17920 : Forces 16 158 14 [1,3,0,11,0,12,6,0,8,13,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20192
  decide +kernel

theorem step17921 : Forces 16 158 14 [1,3,0,11,0,12,6,0,8,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13037 : Forces 16 158 13 [1,3,0,11,0,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17917⟩, True.intro⟩, step17918⟩, True.intro⟩, True.intro⟩, step17919⟩, True.intro⟩, step17920⟩, True.intro⟩, step17921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13038 : Forces 16 158 13 [1,3,0,11,0,0,6,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(417,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step17922 : Forces 16 158 14 [1,3,0,11,0,0,6,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17923 : Forces 16 158 14 [1,3,13,11,0,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17924 : Forces 16 158 14 [1,3,0,11,13,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 9996 [(51,p 0x7cf62c7b143d89325a0e5ca31449883c718838c2),(154,p 0x7cf62c7b143d892e5a0e54931441883c718838c2),(513,p 0x3e7b16318a2e520e4c731439882c518828c2),(256,p 0x3e7316318a2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step22299 : Forces 16 158 16 [1,3,0,11,0,13,6,0,8,12,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22300 : Forces 16 158 16 [1,3,15,11,0,13,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step22301 : Forces 16 158 16 [1,3,0,11,15,13,6,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 10005 [(111,p 0x3e7b163d8a1ec4972d0716830a4144a083c718838c2),(222,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(111,p 0x3e7b163d8a1ac4972d0716830941442083c718838c2),(223,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22302 : Forces 16 158 16 [1,3,0,11,0,13,6,15,8,12,10,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step22303 : Forces 16 158 16 [1,3,0,11,0,13,6,0,8,12,10,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20193 : Forces 16 158 15 [1,3,0,11,0,13,6,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22300⟩, True.intro⟩, step22301⟩, True.intro⟩, True.intro⟩, step22302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17925 : Forces 16 158 14 [1,3,0,11,0,13,6,0,8,12,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20193
  decide +kernel

theorem step17926 : Forces 16 158 14 [1,3,0,11,0,0,6,13,8,12,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step17927 : Forces 16 158 14 [1,3,0,11,0,0,6,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step13039 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17923⟩, True.intro⟩, step17924⟩, step17925⟩, True.intro⟩, step17926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13040 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7441 : Forces 16 158 12 [1,3,0,11,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step13034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13035⟩, True.intro⟩, step13036⟩, step13037⟩, True.intro⟩, step13038⟩, True.intro⟩, step13039⟩, True.intro⟩, step13040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13041 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13042 : Forces 16 158 13 [1,3,12,0,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13043 : Forces 16 158 13 [1,3,0,12,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17928 : Forces 16 158 14 [1,3,0,0,11,12,6,0,8,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step17929 : Forces 16 158 14 [1,3,13,0,11,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17930 : Forces 16 158 14 [1,3,0,13,11,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17931 : Forces 16 158 14 [1,3,0,0,11,12,6,13,8,0,10,0,9,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step17932 : Forces 16 158 14 [1,3,0,0,11,12,6,0,8,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step17933 : Forces 16 158 14 [1,3,0,0,11,12,6,0,8,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step13044 : Forces 16 158 13 [1,3,0,0,11,12,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17929⟩, step17930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17931⟩, True.intro⟩, step17932⟩, True.intro⟩, step17933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13045 : Forces 16 158 13 [1,3,0,0,11,0,6,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step17934 : Forces 16 158 14 [1,3,0,0,11,0,6,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17935 : Forces 16 158 14 [1,3,13,0,11,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17936 : Forces 16 158 14 [1,3,0,13,11,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 102 [(1,p 0x7cf62c7b143d892e5a0e54931441883c718838c2),(1,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(2,p 0x3e7b16318a2e520e4c831439882c518828c2),(6,p 0x3e7b16318a2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17937 : Forces 16 158 14 [1,3,0,0,11,13,6,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step17938 : Forces 16 158 14 [1,3,0,0,11,0,6,13,8,12,10,0,9,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17939 : Forces 16 158 14 [1,3,0,0,11,0,6,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step13046 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17935⟩, step17936⟩, True.intro⟩, step17937⟩, True.intro⟩, step17938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13047 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7442 : Forces 16 158 12 [1,3,0,0,11,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step13041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13042⟩, step13043⟩, True.intro⟩, step13044⟩, True.intro⟩, step13045⟩, True.intro⟩, step13046⟩, True.intro⟩, step13047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13048 : Forces 16 158 13 [1,3,0,0,0,11,6,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step13049 : Forces 16 158 13 [1,3,12,0,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step17940 : Forces 16 158 14 [1,3,0,12,0,11,6,0,8,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step17941 : Forces 16 158 14 [1,3,13,12,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17942 : Forces 16 158 14 [1,3,0,12,13,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17943 : Forces 16 158 14 [1,3,0,12,0,11,6,13,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step22304 : Forces 16 158 16 [1,3,0,12,0,11,6,0,8,13,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22305 : Forces 16 158 16 [1,3,15,12,0,11,6,0,8,13,10,0,9,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step22306 : Forces 16 158 16 [1,3,0,12,15,11,6,0,8,13,10,0,9,5,2] [] Required := by
  refine priced 10005 [(111,p 0x3e7b163d8a1ec4972d0716830a4144a083c718838c2),(222,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(111,p 0x3e7b163d8a1ac4972d0716830941442083c718838c2),(223,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22307 : Forces 16 158 16 [1,3,0,12,0,11,6,15,8,13,10,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step22308 : Forces 16 158 16 [1,3,0,12,0,11,6,0,8,13,10,15,9,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step20194 : Forces 16 158 15 [1,3,0,12,0,11,6,0,8,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22305⟩, True.intro⟩, step22306⟩, True.intro⟩, True.intro⟩, step22307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17944 : Forces 16 158 14 [1,3,0,12,0,11,6,0,8,13,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20194
  decide +kernel

theorem step17945 : Forces 16 158 14 [1,3,0,12,0,11,6,0,8,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13050 : Forces 16 158 13 [1,3,0,12,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17941⟩, True.intro⟩, step17942⟩, True.intro⟩, True.intro⟩, step17943⟩, True.intro⟩, step17944⟩, True.intro⟩, step17945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17946 : Forces 16 158 14 [1,3,0,0,12,11,6,0,8,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step17947 : Forces 16 158 14 [1,3,13,0,12,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17948 : Forces 16 158 14 [1,3,0,13,12,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17949 : Forces 16 158 14 [1,3,0,0,12,11,6,13,8,0,10,0,9,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step17950 : Forces 16 158 14 [1,3,0,0,12,11,6,0,8,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step17951 : Forces 16 158 14 [1,3,0,0,12,11,6,0,8,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step13051 : Forces 16 158 13 [1,3,0,0,12,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17947⟩, step17948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17949⟩, True.intro⟩, step17950⟩, True.intro⟩, step17951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13052 : Forces 16 158 13 [1,3,0,0,0,11,6,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0xf9ec59f314916a40b51c528c4cf34618830c2),(667,p 0x3e6b165cb52452903cd24418820c2),(222,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step13053 : Forces 16 158 13 [1,3,0,0,0,11,6,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 9996 [(444,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(445,p 0x3e631654941c420c3cb24418820c2),(222,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step13054 : Forces 16 158 13 [1,3,0,0,0,11,6,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step7443 : Forces 16 158 12 [1,3,0,0,0,11,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step13048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13049⟩, step13050⟩, step13051⟩, True.intro⟩, True.intro⟩, step13052⟩, True.intro⟩, step13053⟩, True.intro⟩, step13054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7444 : Forces 16 158 12 [1,3,0,0,0,0,6,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f3d8b3662922d4816a3954cf2c518828c2),(555,p 0x1f3d8b325a922d4816a39344f2c518828c2),(278,p 0xf98c5972d4914a4113cb24418820c2),(278,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step7445 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 10001 [(135,p 0x1f3d8b1ec50f624b9683974d13c718838c2),(45,p 0x1f3d8b1ec50f624b9683954d13c718838c2),(586,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(225,p 0xc630890838f2cb1c318818c2),(450,p 0x318c10840f2c91c318818c2)] ?_
  decide +kernel

theorem step7446 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3352 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step7439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7440⟩, step7441⟩, step7442⟩, step7443⟩, True.intro⟩, step7444⟩, True.intro⟩, step7445⟩, True.intro⟩, step7446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3353 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 9999 [(212,p 0x1f7cd524a94839344f34518828c2),(42,p 0x1f6cc524a94839344f34518828c2),(85,p 0x1f6cc524a9483933cf34518828c2),(212,p 0x1f6cc524a9483933cf2c518828c2),(42,p 0x1f64b524a9483933cf24418820c2),(466,p 0x195cb524a9283913cb24418820c2),(551,p 0x195ca524992838f3cb1c318818c2),(127,p 0xa5286962108)] ?_
  decide +kernel

theorem step1399 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32b9683954cf34618830c2),(4,p 0x1f7df356a32b94839344f34518828c2),(4,p 0x1f7d92d6a2ea9283913cb24418820c2),(2,p 0x1f64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3354 : Forces 16 158 11 [1,3,9,0,0,0,6,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41caa678c41862083102),(4,p 0xfbef9ab5195ca41c9a278c41852082902),(4,p 0xfbec96b51754941c89e58841842082102),(2,p 0xfb25ad64c84206962108)] ?_
  decide +kernel

theorem step3355 : Forces 16 158 11 [1,3,9,10,0,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x7df7ce5a8cae5a0e55120a40e51872883942),(317,p 0x7df64c5a8baa520e44f1ca40a51852882942),(635,p 0xfb2c96b5154c841c7962948),(1270,p 0xfb2b96b51544841c7962948),(635,p 0x36cae5ad455121071e294a)] ?_
  decide +kernel

theorem step7447 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step7448 : Forces 16 158 12 [1,3,9,11,10,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step7449 : Forces 16 158 12 [1,3,9,0,10,11,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10005 [(167,p 0x3efbe7ad46572d0714830a41488e41872083902),(500,p 0x3efbe7ad46572d0714830941478c41862083102),(333,p 0x3ec96b59544841c2108),(333,p 0xfb25ad64c84202108),(167,p 0xc6304a52)] ?_
  decide +kernel

theorem step7450 : Forces 16 158 12 [1,3,9,0,10,0,6,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbe7ad464c4a05a4e54a31488e41872083902),(1,p 0x3efbe6ad45cb4a0524e4c831478a41852082902),(6,p 0x3efbe62d45cb4a0524e4c831468a41852082902),(2,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x7d95cb5a84a523c63142108),(7,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step20195 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,8,0,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step20196 : Forces 16 158 15 [1,3,9,14,10,0,6,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step20197 : Forces 16 158 15 [1,3,9,0,10,14,6,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(810,p 0x3ec96b5884202108),(541,p 0x1b64b5ac4210)] ?_
  decide +kernel

theorem step20198 : Forces 16 158 15 [1,3,9,0,10,0,6,14,11,8,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x7df64c5a85ad244831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step22309 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,8,14,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22310 : Forces 16 158 16 [1,3,9,15,10,0,6,0,11,8,14,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0x3ef9ec58d62863125ca41c99062873103186),(4,p 0x3ef98c595250722398a),(2,p 0xf98c608420318c)] ?_
  decide +kernel

theorem step22311 : Forces 16 158 16 [1,3,9,0,10,15,6,0,11,8,14,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0xfbe7b163d8a1ac4992d0714830941478e41872083902),(588,p 0x3e631844841c2108),(589,p 0x6cc6304210)] ?_
  decide +kernel

theorem step22312 : Forces 16 158 16 [1,3,9,0,10,0,6,15,11,8,14,0,0,5,2] [] Required := by
  refine priced 10001 [(258,p 0xfbe7b163d8a1cc48c620630e5ca31488e41872083902),(581,p 0x1f7cc62c631444731458a41852082902),(967,p 0xf98c6073182108)] ?_
  decide +kernel

theorem step24114 : Forces 16 158 17 [1,3,9,0,10,0,6,0,11,8,14,15,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step24115 : Forces 16 158 17 [1,3,9,16,10,0,6,0,11,8,14,15,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step24116 : Forces 16 158 17 [1,3,9,0,10,16,6,0,11,8,14,15,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step24117 : Forces 16 158 17 [1,3,9,0,10,0,6,16,11,8,14,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step25594 : Forces 16 158 18 [1,3,9,0,10,0,6,0,11,8,14,15,16,5,2] [17] Required := by
  refine priced 118 [(4,p 0x2e5a0e54931478c41862083102),(4,p 0x2e520e4c831478c41852082902),(4,p 0x2a4a0e44731458841842082102),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step25595 : Forces 16 158 18 [1,3,9,17,10,0,6,0,11,8,14,15,16,5,2] [] Required := by
  refine collision 2 5 11 14 36 ?_
  decide +kernel

theorem step25596 : Forces 16 158 18 [1,3,9,0,10,17,6,0,11,8,14,15,16,5,2] [] Required := by
  refine collision 5 7 12 15 23 ?_
  decide +kernel

theorem step25597 : Forces 16 158 18 [1,3,9,0,10,0,6,17,11,8,14,15,16,5,2] [] Required := by
  refine collision 6 8 12 15 23 ?_
  decide +kernel

theorem step24118 : Forces 16 158 17 [1,3,9,0,10,0,6,0,11,8,14,15,16,5,2] [] Required := by
  refine splitGap ?_ step25594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25595⟩, True.intro⟩, step25596⟩, True.intro⟩, step25597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22313 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,8,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step24114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24115⟩, True.intro⟩, step24116⟩, True.intro⟩, step24117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22314 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,8,14,0,15,5,2] [] Required := by
  refine collision 9 11 12 15 22 ?_
  decide +kernel

theorem step20199 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,8,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step22309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22310⟩, True.intro⟩, step22311⟩, True.intro⟩, step22312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22313⟩, step22314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22315 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,8,0,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step22316 : Forces 16 158 16 [1,3,9,15,10,0,6,0,11,8,0,14,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step24119 : Forces 16 158 17 [1,3,9,0,10,15,6,0,11,8,0,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step24120 : Forces 16 158 17 [1,3,9,16,10,15,6,0,11,8,0,14,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step24121 : Forces 16 158 17 [1,3,9,0,10,15,6,16,11,8,0,14,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7cf6b0c98b50b5a458a41842082102),(1666,p 0x5ad6)] ?_
  decide +kernel

theorem step24122 : Forces 16 158 17 [1,3,9,0,10,15,6,0,11,8,16,14,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ad4992d0714830a41478e41872083902),(1,p 0xd6b44210)] ?_
  decide +kernel

theorem step24123 : Forces 16 158 17 [1,3,9,0,10,15,6,0,11,8,0,14,16,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step22317 : Forces 16 158 16 [1,3,9,0,10,15,6,0,11,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step24119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24121⟩, True.intro⟩, True.intro⟩, step24122⟩, True.intro⟩, step24123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22318 : Forces 16 158 16 [1,3,9,0,10,0,6,15,11,8,0,14,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0xf9ed61f3d6a1eb48c5a062ce54a31488e41872083902),(976,p 0x3e7b5864c5a85ad244731458a41842082102),(487,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step24124 : Forces 16 158 17 [1,3,9,0,10,0,6,0,11,8,15,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step24125 : Forces 16 158 17 [1,3,9,16,10,0,6,0,11,8,15,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step25598 : Forces 16 158 18 [1,3,9,0,10,16,6,0,11,8,15,14,0,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5172d0714830941478c41862083102),(4,p 0x3e7b583dab1ad517290712830841478c41852082902),(4,p 0x7cf6b0a92838841858841842082102),(2,p 0x1ed6884202108)] ?_
  decide +kernel

theorem step25599 : Forces 16 158 18 [1,3,9,17,10,16,6,0,11,8,15,14,0,5,2] [] Required := by
  refine collision 1 4 10 12 29 ?_
  decide +kernel

theorem step25600 : Forces 16 158 18 [1,3,9,0,10,16,6,17,11,8,15,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step25601 : Forces 16 158 18 [1,3,9,0,10,16,6,0,11,8,15,14,17,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step24126 : Forces 16 158 17 [1,3,9,0,10,16,6,0,11,8,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step25598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24127 : Forces 16 158 17 [1,3,9,0,10,0,6,16,11,8,15,14,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b5844731458a41852082902),(2,p 0xd6b4318c)] ?_
  decide +kernel

theorem step24128 : Forces 16 158 17 [1,3,9,0,10,0,6,0,11,8,15,14,16,5,2] [] Required := by
  refine collision 9 11 12 15 23 ?_
  decide +kernel

theorem step22319 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,8,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step24124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24125⟩, True.intro⟩, step24126⟩, True.intro⟩, step24127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22320 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,8,0,14,15,5,2] [] Required := by
  refine priced 10003 [(714,p 0x3662d42d692a520e44731458a41852082902),(715,p 0x3262d42d692a520e44731458a41842082102),(2142,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20200 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step22315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22316⟩, True.intro⟩, step22317⟩, True.intro⟩, step22318⟩, True.intro⟩, True.intro⟩, step22319⟩, True.intro⟩, step22320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20201 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,8,0,0,14,5,2] [] Required := by
  refine collision 8 10 12 14 19 ?_
  decide +kernel

theorem step17952 : Forces 16 158 14 [1,3,9,0,10,0,6,0,11,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20196⟩, True.intro⟩, step20197⟩, True.intro⟩, step20198⟩, True.intro⟩, True.intro⟩, step20199⟩, step20200⟩, step20201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13055 : Forces 16 158 13 [1,3,9,0,10,0,6,0,11,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17952
  decide +kernel

theorem step7451 : Forces 16 158 12 [1,3,9,0,10,0,6,0,11,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13055
  decide +kernel

theorem step7452 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,8,11,0,0,5,2] [] Required := by
  refine priced 10003 [(328,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(361,p 0x3ef9ec58e628cae5a0e4c831478c41852082902),(32,p 0x3ef9ec58d628cae5a0e4c831468a41852082902),(99,p 0x3ef9ac58c628baa520e44731458a41852082902),(360,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step20202 : Forces 16 158 15 [1,3,9,0,10,0,6,0,0,8,0,11,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step20203 : Forces 16 158 15 [1,3,9,14,10,0,6,0,0,8,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step22321 : Forces 16 158 16 [1,3,9,0,10,14,6,0,0,8,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d0714830941478c41862083102),(4,p 0x1f3dac3e6ad4657290712830841478c41852082902),(4,p 0xf9ed6192d6a2ea92838841858841842082102),(2,p 0xf6b45ad64c84202108)] ?_
  decide +kernel

theorem step22322 : Forces 16 158 16 [1,3,9,15,10,14,6,0,0,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step22323 : Forces 16 158 16 [1,3,9,0,10,14,6,15,0,8,0,11,0,5,2] [] Required := by
  refine priced 10001 [(351,p 0xf9ed61f3d6a325a502d2714930949488e41872083902),(351,p 0x3e7b586cc5a8b94940a49c68a41852082902),(175,p 0x3e7b5864c5a8a92940949c58841842082102),(2281,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step24129 : Forces 16 158 17 [1,3,9,0,10,14,6,0,15,8,0,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step24130 : Forces 16 158 17 [1,3,9,16,10,14,6,0,15,8,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb50c5a4b96838a4184a0a),(4,p 0x7cf6b0f9ab50c5a4b948389418420a),(4,p 0x3e7b5864b5a85ad254941c420c),(2,p 0x1ed68b5ac4210)] ?_
  decide +kernel

theorem step24131 : Forces 16 158 17 [1,3,9,0,10,14,6,16,15,8,0,11,0,5,2] [] Required := by
  refine priced 9998 [(227,p 0x1f3dac3e7ad4356918b40b59c88e41872083902),(682,p 0x7cf6b0d98b50b5a468a41852082902),(2273,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step24132 : Forces 16 158 17 [1,3,9,0,10,14,6,0,15,8,16,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step24133 : Forces 16 158 17 [1,3,9,0,10,14,6,0,15,8,0,11,16,5,2] [] Required := by
  refine collision 8 10 12 15 23 ?_
  decide +kernel

theorem step22324 : Forces 16 158 16 [1,3,9,0,10,14,6,0,15,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24131⟩, True.intro⟩, True.intro⟩, step24132⟩, True.intro⟩, step24133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22325 : Forces 16 158 16 [1,3,9,0,10,14,6,0,0,8,15,11,0,5,2] [] Required := by
  refine priced 9998 [(513,p 0xf9ed60f6ac7b546572d0714830941478e41862083102),(256,p 0xf9ed60f6ac7b54657290712830841478c41852082902),(769,p 0x35ad264210)] ?_
  decide +kernel

theorem step22326 : Forces 16 158 16 [1,3,9,0,10,14,6,0,0,8,0,11,15,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step20204 : Forces 16 158 15 [1,3,9,0,10,14,6,0,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22323⟩, step22324⟩, True.intro⟩, step22325⟩, True.intro⟩, step22326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22327 : Forces 16 158 16 [1,3,9,0,10,0,6,14,0,8,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step22328 : Forces 16 158 16 [1,3,9,15,10,0,6,14,0,8,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step22329 : Forces 16 158 16 [1,3,9,0,10,15,6,14,0,8,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b586cc5a8b94940a49c68a41852082902),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step22330 : Forces 16 158 16 [1,3,9,0,10,0,6,14,15,8,0,11,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b586cc5a85ad244831458a41852082902),(1,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step24134 : Forces 16 158 17 [1,3,9,0,10,0,6,14,0,8,15,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed60f6ac7b5464b4a05a4e54931478c41862083102),(4,p 0xf9ed60f6ac6b5464b4a0524e4c831478c41852082902),(4,p 0x3e7b585ca4a04a4e44731458841842082102),(2,p 0x3dad1294863182108)] ?_
  decide +kernel

theorem step24135 : Forces 16 158 17 [1,3,9,16,10,0,6,14,0,8,15,11,0,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step24136 : Forces 16 158 17 [1,3,9,0,10,16,6,14,0,8,15,11,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step24137 : Forces 16 158 17 [1,3,9,0,10,0,6,14,16,8,15,11,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x7cf6b06b5644731458a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step24138 : Forces 16 158 17 [1,3,9,0,10,0,6,14,0,8,15,11,16,5,2] [] Required := by
  refine collision 9 11 12 15 23 ?_
  decide +kernel

theorem step22331 : Forces 16 158 16 [1,3,9,0,10,0,6,14,0,8,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step24134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24135⟩, True.intro⟩, step24136⟩, True.intro⟩, True.intro⟩, step24137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22332 : Forces 16 158 16 [1,3,9,0,10,0,6,14,0,8,0,11,15,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step20205 : Forces 16 158 15 [1,3,9,0,10,0,6,14,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22328⟩, True.intro⟩, step22329⟩, True.intro⟩, True.intro⟩, step22330⟩, True.intro⟩, step22331⟩, True.intro⟩, step22332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22333 : Forces 16 158 16 [1,3,9,0,10,0,6,0,14,8,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step22334 : Forces 16 158 16 [1,3,9,15,10,0,6,0,14,8,0,11,0,5,2] [] Required := by
  refine priced 84 [(1,p 0xf9ed61f3d6a1cb49929072a498a1cc40e61873083982),(1,p 0xf9ed61f3d6a1ab49929072a498a1cc40c61863083182),(1,p 0xf9ed61f3d6a18b49929072a498a1cc40c61863083182),(3,p 0x1f3dac3e62d431692a520e4c83143188),(3,p 0x7cf6b0c98b515250722398a)] ?_
  decide +kernel

theorem step24139 : Forces 16 158 17 [1,3,9,0,10,15,6,0,14,8,0,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step24140 : Forces 16 158 17 [1,3,9,16,10,15,6,0,14,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step24141 : Forces 16 158 17 [1,3,9,0,10,15,6,16,14,8,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step24142 : Forces 16 158 17 [1,3,9,0,10,15,6,0,14,8,16,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ad4992d0714830941478e41872083902),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step24143 : Forces 16 158 17 [1,3,9,0,10,15,6,0,14,8,0,11,16,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step22335 : Forces 16 158 16 [1,3,9,0,10,15,6,0,14,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24141⟩, True.intro⟩, True.intro⟩, step24142⟩, True.intro⟩, step24143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22336 : Forces 16 158 16 [1,3,9,0,10,0,6,15,14,8,0,11,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b586cc5a85ad244831458a41852082902),(1,p 0x1ad68b5ac318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22337 : Forces 16 158 16 [1,3,9,0,10,0,6,0,14,8,15,11,0,5,2] [] Required := by
  refine priced 10001 [(220,p 0xf9ed60f6ac7b5435a9325a0e54931478e41872083902),(549,p 0x7cf6b07b5635aa2e520e4c831478a41852082902),(110,p 0x7cf6b07b5635aa2a520e44831468a41852082902),(550,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step22338 : Forces 16 158 16 [1,3,9,0,10,0,6,0,14,8,0,11,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step20206 : Forces 16 158 15 [1,3,9,0,10,0,6,0,14,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22334⟩, True.intro⟩, step22335⟩, True.intro⟩, step22336⟩, True.intro⟩, True.intro⟩, step22337⟩, True.intro⟩, step22338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20207 : Forces 16 158 15 [1,3,9,0,10,0,6,0,0,8,14,11,0,5,2] [] Required := by
  refine priced 10007 [(313,p 0x1f3dac1ed58f6a8cb25a0e54931478e41862083102),(625,p 0x1f3dac1ed58d6a8caa520e44831468a41852082902),(624,p 0x4c8420318c)] ?_
  decide +kernel

theorem step20208 : Forces 16 158 15 [1,3,9,0,10,0,6,0,0,8,0,11,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc5a8baa4a0e44731458a41852082902),(1,p 0x5cb5a8aa2420e3c63142108),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step17953 : Forces 16 158 14 [1,3,9,0,10,0,6,0,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step20202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20203⟩, True.intro⟩, step20204⟩, True.intro⟩, step20205⟩, step20206⟩, True.intro⟩, step20207⟩, True.intro⟩, step20208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13056 : Forces 16 158 13 [1,3,9,0,10,0,6,0,0,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17953
  decide +kernel

theorem step7453 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13056
  decide +kernel

theorem step7454 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step3356 : Forces 16 158 11 [1,3,9,0,10,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7448⟩, True.intro⟩, step7449⟩, True.intro⟩, step7450⟩, step7451⟩, True.intro⟩, step7452⟩, step7453⟩, step7454⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
