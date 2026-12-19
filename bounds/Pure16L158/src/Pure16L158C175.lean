import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9946 : Forces 16 158 12 [1,3,0,0,0,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step9947 : Forces 16 158 12 [1,3,11,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step15966 : Forces 16 158 13 [1,3,0,11,0,0,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step15967 : Forces 16 158 13 [1,3,12,11,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15968 : Forces 16 158 13 [1,3,0,11,12,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d492e520e4c731439882c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step21336 : Forces 16 158 15 [1,3,0,11,0,12,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21337 : Forces 16 158 15 [1,3,14,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a9254941c420c3c62902946),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step21338 : Forces 16 158 15 [1,3,0,11,14,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c4a0c2c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step21339 : Forces 16 158 15 [1,3,0,11,0,12,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x1f3d8b325a922d481e31482c418820c2),(556,p 0xa52818c6),(833,p 0x5294)] ?_
  decide +kernel

theorem step25038 : Forces 16 158 17 [1,3,0,11,0,12,10,0,9,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step25039 : Forces 16 158 17 [1,3,16,11,0,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step25936 : Forces 16 158 18 [1,3,0,11,16,12,10,0,9,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25937 : Forces 16 158 18 [1,3,17,11,16,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25938 : Forces 16 158 18 [1,3,0,11,16,12,10,17,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step25939 : Forces 16 158 18 [1,3,0,11,16,12,10,0,9,14,6,17,8,5,2] [] Required := by
  refine collision 4 7 10 15 38 ?_
  decide +kernel

theorem step25040 : Forces 16 158 17 [1,3,0,11,16,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25940 : Forces 16 158 18 [1,3,0,11,0,12,10,16,9,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25941 : Forces 16 158 18 [1,3,17,11,0,12,10,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25942 : Forces 16 158 18 [1,3,0,11,17,12,10,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 11 29 ?_
  decide +kernel

theorem step25943 : Forces 16 158 18 [1,3,0,11,0,12,10,16,9,14,6,17,8,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step25041 : Forces 16 158 17 [1,3,0,11,0,12,10,16,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25941⟩, True.intro⟩, step25942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25042 : Forces 16 158 17 [1,3,0,11,0,12,10,0,9,14,6,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step23146 : Forces 16 158 16 [1,3,0,11,0,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25039⟩, True.intro⟩, step25040⟩, True.intro⟩, True.intro⟩, step25041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21340 : Forces 16 158 15 [1,3,0,11,0,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23146
  decide +kernel

theorem step21341 : Forces 16 158 15 [1,3,0,11,0,12,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step19563 : Forces 16 158 14 [1,3,0,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21337⟩, True.intro⟩, step21338⟩, True.intro⟩, True.intro⟩, step21339⟩, True.intro⟩, step21340⟩, True.intro⟩, step21341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15969 : Forces 16 158 13 [1,3,0,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19563
  decide +kernel

theorem step15970 : Forces 16 158 13 [1,3,0,11,0,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(39,p 0xf9ec59f354918a40b51caa2394834518828c2),(39,p 0xf9ec59b314916a40b51c9a239482c518828c2),(742,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(39,p 0xf9ec5992d4916a40a51c99e314824418820c2),(391,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step15971 : Forces 16 158 13 [1,3,0,11,0,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 10000 [(70,p 0xf9ec58f6286b125cb41cba641483c618830c2),(699,p 0xf9ec58e62863125cb41c9a2394834518828c2),(70,p 0x7cf62c63145cb41c9a239482c518828c2),(490,p 0x21081e294a1c318818c2)] ?_
  decide +kernel

theorem step15972 : Forces 16 158 13 [1,3,0,11,0,0,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step9948 : Forces 16 158 12 [1,3,0,11,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15967⟩, True.intro⟩, step15968⟩, step15969⟩, True.intro⟩, step15970⟩, True.intro⟩, step15971⟩, True.intro⟩, step15972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15973 : Forces 16 158 13 [1,3,0,0,11,0,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step15974 : Forces 16 158 13 [1,3,12,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15975 : Forces 16 158 13 [1,3,0,12,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d492e520e4c731439882c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step21342 : Forces 16 158 15 [1,3,0,0,11,12,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step25043 : Forces 16 158 17 [1,3,14,0,11,12,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step25044 : Forces 16 158 17 [1,3,14,16,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step25045 : Forces 16 158 17 [1,3,14,0,11,12,10,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b52068a41852082902),(2,p 0x5294)] ?_
  decide +kernel

theorem step25046 : Forces 16 158 17 [1,3,14,0,11,12,10,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step25047 : Forces 16 158 17 [1,3,14,0,11,12,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23147 : Forces 16 158 16 [1,3,14,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25045⟩, True.intro⟩, step25046⟩, True.intro⟩, step25047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21343 : Forces 16 158 15 [1,3,14,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23147
  decide +kernel

theorem step21344 : Forces 16 158 15 [1,3,0,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step21345 : Forces 16 158 15 [1,3,0,0,11,12,10,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step21346 : Forces 16 158 15 [1,3,0,0,11,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step21347 : Forces 16 158 15 [1,3,0,0,11,12,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step19564 : Forces 16 158 14 [1,3,0,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21343⟩, step21344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21345⟩, True.intro⟩, step21346⟩, True.intro⟩, step21347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15976 : Forces 16 158 13 [1,3,0,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19564
  decide +kernel

theorem step15977 : Forces 16 158 13 [1,3,0,0,11,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(196,p 0xf9ec59b314916a40b51c992628f2c518828c2),(588,p 0xf9ec5992d4916a40b51c990628f2c518828c2),(196,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(196,p 0x3663165ca52478c62891c318818c2),(197,p 0x18c60b52878c62891c318818c2)] ?_
  decide +kernel

theorem step15978 : Forces 16 158 13 [1,3,0,0,11,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(513,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(256,p 0xf9ec58d62863125cb41c990628f2c518828c2),(513,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step15979 : Forces 16 158 13 [1,3,0,0,11,0,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step9949 : Forces 16 158 12 [1,3,0,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15974⟩, step15975⟩, True.intro⟩, step15976⟩, True.intro⟩, step15977⟩, True.intro⟩, step15978⟩, True.intro⟩, step15979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15980 : Forces 16 158 13 [1,3,0,0,0,11,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15981 : Forces 16 158 13 [1,3,12,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21348 : Forces 16 158 15 [1,3,0,12,0,11,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21349 : Forces 16 158 15 [1,3,14,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a9254941c420c3c62902946),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step21350 : Forces 16 158 15 [1,3,0,12,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(385,p 0x7cf62cf9aa4972d0714830941442083c618830c2),(256,p 0x3e7b1664b524b948389418420a2c518828c2),(256,p 0x1f3d8b325a925c941c4a0c2c518828c2),(385,p 0xa52818c6)] ?_
  decide +kernel

theorem step25048 : Forces 16 158 17 [1,3,0,12,0,11,10,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step25049 : Forces 16 158 17 [1,3,16,12,0,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1f3d8b325a922d4814a3911ca40a51852882942),(666,p 0x1f358b2e5a9229481e3148)] ?_
  decide +kernel

theorem step25050 : Forces 16 158 17 [1,3,0,12,16,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step25944 : Forces 16 158 18 [1,3,0,12,0,11,10,14,9,16,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25945 : Forces 16 158 18 [1,3,17,12,0,11,10,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step25946 : Forces 16 158 18 [1,3,0,12,17,11,10,14,9,16,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63142c518828c2)] ?_
  decide +kernel

theorem step25947 : Forces 16 158 18 [1,3,0,12,0,11,10,14,9,16,6,17,8,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step25051 : Forces 16 158 17 [1,3,0,12,0,11,10,14,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25945⟩, True.intro⟩, step25946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25052 : Forces 16 158 17 [1,3,0,12,0,11,10,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step23148 : Forces 16 158 16 [1,3,0,12,0,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25049⟩, True.intro⟩, step25050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25051⟩, True.intro⟩, step25052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21351 : Forces 16 158 15 [1,3,0,12,0,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23148
  decide +kernel

theorem step25053 : Forces 16 158 17 [1,3,0,12,0,11,10,0,9,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step25054 : Forces 16 158 17 [1,3,16,12,0,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step25948 : Forces 16 158 18 [1,3,0,12,16,11,10,0,9,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25949 : Forces 16 158 18 [1,3,17,12,16,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25950 : Forces 16 158 18 [1,3,0,12,16,11,10,17,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step25951 : Forces 16 158 18 [1,3,0,12,16,11,10,0,9,14,6,17,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step25055 : Forces 16 158 17 [1,3,0,12,16,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25952 : Forces 16 158 18 [1,3,0,12,0,11,10,16,9,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25953 : Forces 16 158 18 [1,3,17,12,0,11,10,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25954 : Forces 16 158 18 [1,3,0,12,17,11,10,16,9,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step25955 : Forces 16 158 18 [1,3,0,12,0,11,10,16,9,14,6,17,8,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step25056 : Forces 16 158 17 [1,3,0,12,0,11,10,16,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25953⟩, True.intro⟩, step25954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25057 : Forces 16 158 17 [1,3,0,12,0,11,10,0,9,14,6,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step23149 : Forces 16 158 16 [1,3,0,12,0,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25054⟩, True.intro⟩, step25055⟩, True.intro⟩, True.intro⟩, step25056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21352 : Forces 16 158 15 [1,3,0,12,0,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23149
  decide +kernel

theorem step21353 : Forces 16 158 15 [1,3,0,12,0,11,10,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19565 : Forces 16 158 14 [1,3,0,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21349⟩, True.intro⟩, step21350⟩, True.intro⟩, True.intro⟩, step21351⟩, True.intro⟩, step21352⟩, True.intro⟩, step21353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15982 : Forces 16 158 13 [1,3,0,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19565
  decide +kernel

theorem step21354 : Forces 16 158 15 [1,3,0,0,12,11,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step21355 : Forces 16 158 15 [1,3,14,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62cc96a497250712830841468a41852082902),(2,p 0x318c16a5084202108)] ?_
  decide +kernel

theorem step21356 : Forces 16 158 15 [1,3,0,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(385,p 0x7cf62cf9aa4972d0714830941442083c618830c2),(256,p 0x3e7b1664b524b948389418420a2c518828c2),(256,p 0x1f3d8b325a925c941c4a0c2c518828c2),(385,p 0xa52818c6)] ?_
  decide +kernel

theorem step21357 : Forces 16 158 15 [1,3,0,0,12,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step21358 : Forces 16 158 15 [1,3,0,0,12,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step21359 : Forces 16 158 15 [1,3,0,0,12,11,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step19566 : Forces 16 158 14 [1,3,0,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21355⟩, step21356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21357⟩, True.intro⟩, step21358⟩, True.intro⟩, step21359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15983 : Forces 16 158 13 [1,3,0,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19566
  decide +kernel

theorem step15984 : Forces 16 158 13 [1,3,0,0,0,11,10,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step15985 : Forces 16 158 13 [1,3,0,0,0,11,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step15986 : Forces 16 158 13 [1,3,0,0,0,11,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step9950 : Forces 16 158 12 [1,3,0,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15981⟩, step15982⟩, step15983⟩, True.intro⟩, True.intro⟩, step15984⟩, True.intro⟩, step15985⟩, True.intro⟩, step15986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9951 : Forces 16 158 12 [1,3,0,0,0,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(844,p 0x1f3d8b325a922d4816a39344f2c518828c2),(253,p 0xf9ec5992d4916a41344b24418820c2),(127,p 0xc630b94a48d2c91c318818c2),(42,p 0xb94a48d2c91c318818c2),(126,p 0x14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step9952 : Forces 16 158 12 [1,3,0,0,0,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(147,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(637,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(49,p 0xc630990838f2c91c318818c2),(442,p 0x318c10840f2c91c318818c2),(49,p 0x10840d2c91c318818c2),(441,p 0x1a59218c6)] ?_
  decide +kernel

theorem step9953 : Forces 16 158 12 [1,3,0,0,0,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4565 : Forces 16 158 11 [1,3,0,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step9946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9947⟩, step9948⟩, step9949⟩, step9950⟩, True.intro⟩, step9951⟩, True.intro⟩, step9952⟩, True.intro⟩, step9953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4566 : Forces 16 158 11 [1,3,0,0,0,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x3e7b167cd52462905d74d134618830c2),(3,p 0x3e7b1664b5245a9055344d2c518828c2),(1,p 0x3e7b1664b5245a905533cd2c518828c2),(1,p 0x5a943cd2c91c318818c2)] ?_
  decide +kernel

theorem step4567 : Forces 16 158 11 [1,3,0,0,0,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine priced 10002 [(385,p 0x3e7b163d8a1ec4995d74d134618830c2),(192,p 0x3e7b163d8a18c4975d54cf34618830c2),(192,p 0x18c6133cd2c91c318818c2),(769,p 0x18c6113cd2c91c318818c2),(193,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step4568 : Forces 16 158 11 [1,3,0,0,0,0,0,0,9,0,6,10,8,5,2] [] Required := by
  refine priced 118 [(4,p 0xf98a4975d54cf34618830c2),(4,p 0xd98a49755344f34518828c2),(4,p 0xb96a4954d13cb24418820c2),(2,p 0x14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1727 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,9,6,0,8,5,2] [] Required := by
  refine collision 9 11 12 15 15 ?_
  decide +kernel

theorem step1728 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,0,6,9,8,5,2] [] Required := by
  refine collision 10 12 12 15 15 ?_
  decide +kernel

theorem step258 : Forces 16 158 7 [1,3,0,0,0,0,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x3e7b587df6575554cf34618830c2),(371,p 0x3e7b587d965555344d2c518828c2),(370,p 0x3e7b586595d54d13cb24418820c2)] ?_
  decide +kernel

theorem step822 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,0,0,0,6,5,2] [8] Required := by
  refine priced 118 [(4,p 0x1f7df6575d54cf34618830c2),(4,p 0x1f7db65755344f34518828c2),(4,p 0x1f6575d54d13cb24418820c2),(2,p 0x195d54d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step823 : Forces 16 158 9 [1,3,8,0,0,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 14 11 ?_
  decide +kernel

theorem step824 : Forces 16 158 9 [1,3,0,8,0,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(200,p 0xfbefb2baa9a2394834618830c2),(67,p 0xfbedaebaa9a239482c518828c2),(333,p 0xfbecaebaa99e39482c518828c2),(600,p 0xfb6baeaa689e314824418820c2),(67,p 0xdaebae9a279a294824418820c2),(533,p 0xbaa9a279a294a)] ?_
  decide +kernel

end Pure16L158
