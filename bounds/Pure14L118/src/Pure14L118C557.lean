import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8664 : Forces 14 118 9 [1,4,0,3,0,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step8665 : Forces 14 118 9 [1,4,8,3,0,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 4 10 13 15 ?_
  decide +kernel

theorem step8666 : Forces 14 118 9 [1,4,0,3,8,0,0,0,0,0,6,7,2] [] Required := by
  refine priced 9997 [(204,p 0x6db5d54c8314418834518828c2),(408,p 0x6db5d54c8314398834518828c2),(204,p 0x6db5d34c8314398834518828c2),(204,p 0x6d74d344731439882c518828c2),(204,p 0x2689e318c),(205,p 0x2239ce)] ?_
  decide +kernel

theorem step33438 : Forces 14 118 11 [1,4,0,3,0,8,0,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step33439 : Forces 14 118 11 [1,4,10,3,0,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33440 : Forces 14 118 11 [1,4,0,3,10,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33441 : Forces 14 118 11 [1,4,0,3,0,8,10,0,0,0,6,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36baa4a0e25061e39482c418820c2),(769,p 0x36ba64a0e21061e394824418820c2),(770,p 0x264210)] ?_
  decide +kernel

theorem step63966 : Forces 14 118 12 [1,4,0,3,0,8,0,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63967 : Forces 14 118 12 [1,4,11,3,0,8,0,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step63968 : Forces 14 118 12 [1,4,0,3,11,8,0,10,0,0,6,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step63969 : Forces 14 118 12 [1,4,0,3,0,8,11,10,0,0,6,7,2] [] Required := by
  refine priced 10005 [(455,p 0x1b6cb4a04a4e252622414834518828c2),(909,p 0xdae4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step110910 : Forces 14 118 13 [1,4,0,3,0,8,0,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110911 : Forces 14 118 13 [1,4,12,3,0,8,0,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110912 : Forces 14 118 13 [1,4,0,3,12,8,0,10,11,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167667 : Forces 14 118 15 [1,4,0,3,0,8,12,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167668 : Forces 14 118 15 [1,4,14,3,0,8,12,10,11,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step167669 : Forces 14 118 15 [1,4,0,3,14,8,12,10,11,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step167670 : Forces 14 118 15 [1,4,0,3,0,8,12,10,11,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step149577 : Forces 14 118 14 [1,4,0,3,0,8,12,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step167667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167668⟩, True.intro⟩, step167669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110913 : Forces 14 118 13 [1,4,0,3,0,8,12,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149577
  decide +kernel

theorem step110914 : Forces 14 118 13 [1,4,0,3,0,8,0,10,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63970 : Forces 14 118 12 [1,4,0,3,0,8,0,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step110910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110911⟩, True.intro⟩, step110912⟩, True.intro⟩, step110913⟩, True.intro⟩, True.intro⟩, step110914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63971 : Forces 14 118 12 [1,4,0,3,0,8,0,10,0,11,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step33442 : Forces 14 118 11 [1,4,0,3,0,8,0,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step63966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63967⟩, True.intro⟩, step63968⟩, True.intro⟩, step63969⟩, True.intro⟩, step63970⟩, step63971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63972 : Forces 14 118 12 [1,4,0,3,0,8,0,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step63973 : Forces 14 118 12 [1,4,11,3,0,8,0,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step63974 : Forces 14 118 12 [1,4,0,3,11,8,0,0,10,0,6,7,2] [] Required := by
  refine priced 10005 [(312,p 0x1b35492ea92730839441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492e992730839439c834518828c2),(624,p 0x2239ce)] ?_
  decide +kernel

theorem step63975 : Forces 14 118 12 [1,4,0,3,0,8,11,0,10,0,6,7,2] [] Required := by
  refine priced 10005 [(455,p 0x1b35492e4a0e250622414834518828c2),(909,p 0x1b2d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110915 : Forces 14 118 13 [1,4,0,3,0,8,0,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110916 : Forces 14 118 13 [1,4,12,3,0,8,0,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110917 : Forces 14 118 13 [1,4,0,3,12,8,0,11,10,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167671 : Forces 14 118 15 [1,4,0,3,0,8,12,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167672 : Forces 14 118 15 [1,4,14,3,0,8,12,11,10,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step167673 : Forces 14 118 15 [1,4,0,3,14,8,12,11,10,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5245a9034518828c2)] ?_
  decide +kernel

theorem step167674 : Forces 14 118 15 [1,4,0,3,0,8,12,11,10,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step149578 : Forces 14 118 14 [1,4,0,3,0,8,12,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step167671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167672⟩, True.intro⟩, step167673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110918 : Forces 14 118 13 [1,4,0,3,0,8,12,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149578
  decide +kernel

theorem step110919 : Forces 14 118 13 [1,4,0,3,0,8,0,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63976 : Forces 14 118 12 [1,4,0,3,0,8,0,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step110915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110916⟩, True.intro⟩, step110917⟩, True.intro⟩, step110918⟩, True.intro⟩, True.intro⟩, step110919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63977 : Forces 14 118 12 [1,4,0,3,0,8,0,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33443 : Forces 14 118 11 [1,4,0,3,0,8,0,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step63972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63973⟩, True.intro⟩, step63974⟩, True.intro⟩, step63975⟩, step63976⟩, True.intro⟩, step63977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33444 : Forces 14 118 11 [1,4,0,3,0,8,0,0,0,10,6,7,2] [] Required := by
  refine priced 9998 [(222,p 0x1b5d524e622394834518828c2),(445,p 0x1b55320e61e39482c418820c2),(222,p 0x1b55320e61e394824418820c2),(444,p 0x174d120e61e394824418820c2),(111,p 0x174d120e61a314824418820c2)] ?_
  decide +kernel

theorem step17827 : Forces 14 118 10 [1,4,0,3,0,8,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step33438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33439⟩, True.intro⟩, step33440⟩, True.intro⟩, step33441⟩, step33442⟩, step33443⟩, step33444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8667 : Forces 14 118 9 [1,4,0,3,0,8,0,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step17827
  decide +kernel

theorem step33445 : Forces 14 118 11 [1,4,0,3,0,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33446 : Forces 14 118 11 [1,4,10,3,0,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33447 : Forces 14 118 11 [1,4,0,3,10,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step33448 : Forces 14 118 11 [1,4,0,3,0,10,8,0,0,0,6,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36baa4a0e25061e39482c418820c2),(769,p 0x36ba64a0e21061e394824418820c2),(770,p 0x264210)] ?_
  decide +kernel

theorem step63978 : Forces 14 118 12 [1,4,0,3,0,0,8,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63979 : Forces 14 118 12 [1,4,11,3,0,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step63980 : Forces 14 118 12 [1,4,0,3,11,0,8,10,0,0,6,7,2] [] Required := by
  refine priced 9999 [(690,p 0x1b6cb4a0524e4c8314418834518828c2),(115,p 0x1b5ca4a04a4e4c831439882c518828c2),(229,p 0x1b5ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step63981 : Forces 14 118 12 [1,4,0,3,0,11,8,10,0,0,6,7,2] [] Required := by
  refine priced 10004 [(286,p 0x1b6cb4a0524e25262241482c518828c2),(571,p 0xdae4a5025271e39482c418820c2),(572,p 0xdae4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step110920 : Forces 14 118 13 [1,4,0,3,0,0,8,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step110921 : Forces 14 118 13 [1,4,12,3,0,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110922 : Forces 14 118 13 [1,4,0,3,12,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167675 : Forces 14 118 15 [1,4,0,3,0,12,8,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167676 : Forces 14 118 15 [1,4,14,3,0,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step167677 : Forces 14 118 15 [1,4,0,3,14,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step167678 : Forces 14 118 15 [1,4,0,3,0,12,8,10,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step149579 : Forces 14 118 14 [1,4,0,3,0,12,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step167675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167676⟩, True.intro⟩, step167677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110923 : Forces 14 118 13 [1,4,0,3,0,12,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149579
  decide +kernel

theorem step110924 : Forces 14 118 13 [1,4,0,3,0,0,8,10,11,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63982 : Forces 14 118 12 [1,4,0,3,0,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step110920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110921⟩, True.intro⟩, step110922⟩, step110923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63983 : Forces 14 118 12 [1,4,0,3,0,0,8,10,0,11,6,7,2] [] Required := by
  refine priced 10000 [(500,p 0xd96940a49c9a239482c518828c2),(167,p 0xb94940a49c8a239482c518828c2),(666,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step33449 : Forces 14 118 11 [1,4,0,3,0,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step63978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63979⟩, True.intro⟩, step63980⟩, step63981⟩, True.intro⟩, True.intro⟩, step63982⟩, step63983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63984 : Forces 14 118 12 [1,4,0,3,0,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step63985 : Forces 14 118 12 [1,4,11,3,0,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step63986 : Forces 14 118 12 [1,4,0,3,11,0,8,0,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step63987 : Forces 14 118 12 [1,4,0,3,0,11,8,0,10,0,6,7,2] [] Required := by
  refine priced 9999 [(345,p 0x1b35492e520e25062239482c518828c2),(689,p 0x1b2d49264a0e21061e39482c418820c2),(345,p 0x1b2d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110925 : Forces 14 118 13 [1,4,0,3,0,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step110926 : Forces 14 118 13 [1,4,12,3,0,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110927 : Forces 14 118 13 [1,4,0,3,12,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167679 : Forces 14 118 15 [1,4,0,3,0,12,8,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167680 : Forces 14 118 15 [1,4,14,3,0,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step167681 : Forces 14 118 15 [1,4,0,3,14,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step167682 : Forces 14 118 15 [1,4,0,3,0,12,8,11,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step149580 : Forces 14 118 14 [1,4,0,3,0,12,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step167679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167680⟩, True.intro⟩, step167681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110928 : Forces 14 118 13 [1,4,0,3,0,12,8,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149580
  decide +kernel

theorem step110929 : Forces 14 118 13 [1,4,0,3,0,0,8,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step63988 : Forces 14 118 12 [1,4,0,3,0,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step110925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110926⟩, True.intro⟩, step110927⟩, step110928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63989 : Forces 14 118 12 [1,4,0,3,0,0,8,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33450 : Forces 14 118 11 [1,4,0,3,0,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step63984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63985⟩, True.intro⟩, step63986⟩, step63987⟩, True.intro⟩, step63988⟩, True.intro⟩, step63989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33451 : Forces 14 118 11 [1,4,0,3,0,0,8,0,0,10,6,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b54941c89e39482c518828c2),(1,p 0x1b54941c89e39482c418820c2),(4,p 0x1754941c89e314824418820c2),(2,p 0x21081a294a),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step17828 : Forces 14 118 10 [1,4,0,3,0,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step33445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33446⟩, True.intro⟩, step33447⟩, step33448⟩, True.intro⟩, step33449⟩, step33450⟩, step33451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8668 : Forces 14 118 9 [1,4,0,3,0,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step17828
  decide +kernel

theorem step33452 : Forces 14 118 11 [1,4,0,3,0,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step33453 : Forces 14 118 11 [1,4,10,3,0,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step33454 : Forces 14 118 11 [1,4,0,3,10,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step63990 : Forces 14 118 12 [1,4,0,3,0,10,0,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63991 : Forces 14 118 12 [1,4,11,3,0,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step63992 : Forces 14 118 12 [1,4,0,3,11,10,0,8,0,0,6,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step110930 : Forces 14 118 13 [1,4,0,3,0,10,11,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110931 : Forces 14 118 13 [1,4,12,3,0,10,11,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110932 : Forces 14 118 13 [1,4,0,3,12,10,11,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167683 : Forces 14 118 15 [1,4,0,3,0,10,11,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167684 : Forces 14 118 15 [1,4,14,3,0,10,11,8,12,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step183109 : Forces 14 118 17 [1,4,0,3,14,10,11,8,12,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183110 : Forces 14 118 17 [1,4,16,3,14,10,11,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step183111 : Forces 14 118 17 [1,4,0,3,14,10,11,8,12,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177440 : Forces 14 118 16 [1,4,0,3,14,10,11,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step183109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167685 : Forces 14 118 15 [1,4,0,3,14,10,11,8,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177440
  decide +kernel

theorem step167686 : Forces 14 118 15 [1,4,0,3,0,10,11,8,12,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step149581 : Forces 14 118 14 [1,4,0,3,0,10,11,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step167683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167684⟩, True.intro⟩, step167685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110933 : Forces 14 118 13 [1,4,0,3,0,10,11,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149581
  decide +kernel

theorem step110934 : Forces 14 118 13 [1,4,0,3,0,10,11,8,0,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step63993 : Forces 14 118 12 [1,4,0,3,0,10,11,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step110930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110931⟩, True.intro⟩, step110932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110933⟩, step110934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110935 : Forces 14 118 13 [1,4,0,3,0,10,0,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110936 : Forces 14 118 13 [1,4,12,3,0,10,0,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110937 : Forces 14 118 13 [1,4,0,3,12,10,0,8,11,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167687 : Forces 14 118 15 [1,4,0,3,0,10,12,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167688 : Forces 14 118 15 [1,4,14,3,0,10,12,8,11,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step183112 : Forces 14 118 17 [1,4,0,3,14,10,12,8,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183113 : Forces 14 118 17 [1,4,16,3,14,10,12,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step183114 : Forces 14 118 17 [1,4,0,3,14,10,12,8,11,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step177441 : Forces 14 118 16 [1,4,0,3,14,10,12,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step183112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167689 : Forces 14 118 15 [1,4,0,3,14,10,12,8,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177441
  decide +kernel

theorem step167690 : Forces 14 118 15 [1,4,0,3,0,10,12,8,11,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step149582 : Forces 14 118 14 [1,4,0,3,0,10,12,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step167687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167688⟩, True.intro⟩, step167689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110938 : Forces 14 118 13 [1,4,0,3,0,10,12,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149582
  decide +kernel

theorem step110939 : Forces 14 118 13 [1,4,0,3,0,10,0,8,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63994 : Forces 14 118 12 [1,4,0,3,0,10,0,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step110935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110936⟩, True.intro⟩, step110937⟩, True.intro⟩, step110938⟩, True.intro⟩, True.intro⟩, step110939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63995 : Forces 14 118 12 [1,4,0,3,0,10,0,8,0,11,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xb94941120e61e314824418820c2),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step33455 : Forces 14 118 11 [1,4,0,3,0,10,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step63990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63991⟩, True.intro⟩, step63992⟩, True.intro⟩, step63993⟩, True.intro⟩, step63994⟩, step63995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63996 : Forces 14 118 12 [1,4,0,3,0,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63997 : Forces 14 118 12 [1,4,11,3,0,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step63998 : Forces 14 118 12 [1,4,0,3,11,0,10,8,0,0,6,7,2] [] Required := by
  refine priced 9999 [(690,p 0x1b6cb4a0524e4c8314418834518828c2),(115,p 0x1b5ca4a04a4e4c831439882c518828c2),(229,p 0x1b5ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step110940 : Forces 14 118 13 [1,4,0,3,0,11,10,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110941 : Forces 14 118 13 [1,4,12,3,0,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110942 : Forces 14 118 13 [1,4,0,3,12,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167691 : Forces 14 118 15 [1,4,0,3,0,11,10,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167692 : Forces 14 118 15 [1,4,14,3,0,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step183115 : Forces 14 118 17 [1,4,0,3,14,11,10,8,12,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183116 : Forces 14 118 17 [1,4,16,3,14,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step183117 : Forces 14 118 17 [1,4,0,3,14,11,10,8,12,16,6,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step177442 : Forces 14 118 16 [1,4,0,3,14,11,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step183115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167693 : Forces 14 118 15 [1,4,0,3,14,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177442
  decide +kernel

theorem step167694 : Forces 14 118 15 [1,4,0,3,0,11,10,8,12,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step149583 : Forces 14 118 14 [1,4,0,3,0,11,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step167691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167692⟩, True.intro⟩, step167693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110943 : Forces 14 118 13 [1,4,0,3,0,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149583
  decide +kernel

theorem step110944 : Forces 14 118 13 [1,4,0,3,0,11,10,8,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63999 : Forces 14 118 12 [1,4,0,3,0,11,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step110940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110941⟩, True.intro⟩, step110942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110943⟩, step110944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110945 : Forces 14 118 13 [1,4,0,3,0,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step110946 : Forces 14 118 13 [1,4,12,3,0,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110947 : Forces 14 118 13 [1,4,0,3,12,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167695 : Forces 14 118 15 [1,4,0,3,0,12,10,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167696 : Forces 14 118 15 [1,4,14,3,0,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step167697 : Forces 14 118 15 [1,4,0,3,14,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step167698 : Forces 14 118 15 [1,4,0,3,0,12,10,8,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step149584 : Forces 14 118 14 [1,4,0,3,0,12,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step167695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167696⟩, True.intro⟩, step167697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110948 : Forces 14 118 13 [1,4,0,3,0,12,10,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149584
  decide +kernel

theorem step110949 : Forces 14 118 13 [1,4,0,3,0,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step64000 : Forces 14 118 12 [1,4,0,3,0,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step110945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110946⟩, True.intro⟩, step110947⟩, step110948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64001 : Forces 14 118 12 [1,4,0,3,0,0,10,8,0,11,6,7,2] [] Required := by
  refine priced 10002 [(222,p 0xd96940949c89e39482c518828c2),(889,p 0xb94940949c89e314824418820c2),(445,p 0x5c94a089a314824418820c2),(888,p 0x94a46962948)] ?_
  decide +kernel

theorem step33456 : Forces 14 118 11 [1,4,0,3,0,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step63996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63997⟩, True.intro⟩, step63998⟩, step63999⟩, True.intro⟩, True.intro⟩, step64000⟩, step64001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64002 : Forces 14 118 12 [1,4,0,3,0,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step64003 : Forces 14 118 12 [1,4,11,3,0,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step64004 : Forces 14 118 12 [1,4,0,3,11,0,0,8,10,0,6,7,2] [] Required := by
  refine priced 4999 [(345,p 0x1b354916a4154c8314398834518828c2),(172,p 0x1b2d4914a41344731439882c518828c2),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step110950 : Forces 14 118 13 [1,4,0,3,0,11,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step110951 : Forces 14 118 13 [1,4,12,3,0,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110952 : Forces 14 118 13 [1,4,0,3,12,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167699 : Forces 14 118 15 [1,4,0,3,0,11,12,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167700 : Forces 14 118 15 [1,4,14,3,0,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step183118 : Forces 14 118 17 [1,4,0,3,14,11,12,8,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183119 : Forces 14 118 17 [1,4,16,3,14,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step183120 : Forces 14 118 17 [1,4,0,3,14,11,12,8,10,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step177443 : Forces 14 118 16 [1,4,0,3,14,11,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step183118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167701 : Forces 14 118 15 [1,4,0,3,14,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177443
  decide +kernel

theorem step167702 : Forces 14 118 15 [1,4,0,3,0,11,12,8,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step149585 : Forces 14 118 14 [1,4,0,3,0,11,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step167699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167700⟩, True.intro⟩, step167701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110953 : Forces 14 118 13 [1,4,0,3,0,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149585
  decide +kernel

theorem step110954 : Forces 14 118 13 [1,4,0,3,0,11,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step64005 : Forces 14 118 12 [1,4,0,3,0,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step110950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110951⟩, True.intro⟩, step110952⟩, True.intro⟩, step110953⟩, True.intro⟩, True.intro⟩, step110954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110955 : Forces 14 118 13 [1,4,0,3,0,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step110956 : Forces 14 118 13 [1,4,12,3,0,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step110957 : Forces 14 118 13 [1,4,0,3,12,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167703 : Forces 14 118 15 [1,4,0,3,0,12,11,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167704 : Forces 14 118 15 [1,4,14,3,0,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step167705 : Forces 14 118 15 [1,4,0,3,14,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step167706 : Forces 14 118 15 [1,4,0,3,0,12,11,8,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step149586 : Forces 14 118 14 [1,4,0,3,0,12,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step167703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167704⟩, True.intro⟩, step167705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110958 : Forces 14 118 13 [1,4,0,3,0,12,11,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step149586
  decide +kernel

theorem step110959 : Forces 14 118 13 [1,4,0,3,0,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step64006 : Forces 14 118 12 [1,4,0,3,0,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step110955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110956⟩, True.intro⟩, step110957⟩, step110958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64007 : Forces 14 118 12 [1,4,0,3,0,0,0,8,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step33457 : Forces 14 118 11 [1,4,0,3,0,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step64002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64003⟩, True.intro⟩, step64004⟩, step64005⟩, step64006⟩, True.intro⟩, True.intro⟩, step64007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33458 : Forces 14 118 11 [1,4,0,3,0,0,0,8,0,10,6,7,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35282a9a2414834518828c2),(167,p 0x1b2d282a8a241482c518828c2),(167,p 0x1529282689e31482c418820c2),(500,p 0x1529282689e314824418820c2),(166,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step17829 : Forces 14 118 10 [1,4,0,3,0,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step33452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33453⟩, True.intro⟩, step33454⟩, step33455⟩, step33456⟩, True.intro⟩, step33457⟩, step33458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8669 : Forces 14 118 9 [1,4,0,3,0,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step17829
  decide +kernel

theorem step8670 : Forces 14 118 9 [1,4,0,3,0,0,0,0,8,0,6,7,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524ba699e39482c518828c2),(1,p 0x5ca5249a679a314824418820c2),(2,p 0x2279a294a),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step8671 : Forces 14 118 9 [1,4,0,3,0,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 10000 [(667,p 0x36baa89e39482c518828c2),(666,p 0x2aaa689e314824418820c2),(667,p 0x44739c294a)] ?_
  decide +kernel

theorem step3575 : Forces 14 118 8 [1,4,0,3,0,0,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step8664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8665⟩, True.intro⟩, step8666⟩, step8667⟩, step8668⟩, step8669⟩, step8670⟩, step8671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3576 : Forces 14 118 8 [1,4,0,3,0,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa9a2394834518828c2),(2,p 0x36daaaa689e314824418820c2),(2,p 0xdaa9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step3577 : Forces 14 118 8 [1,4,7,3,0,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5d54d11ca40c51852882942),(2,p 0x36daaaa689e3148),(2,p 0xdaa9a689e314a)] ?_
  decide +kernel

theorem step3578 : Forces 14 118 8 [1,4,0,3,7,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(517,p 0x1b6db5d54c8314418834518828c2),(173,p 0x1b6db5d54c8314398834518828c2),(344,p 0x1b6d755344731439882c518828c2),(173,p 0x2d6b2689e318c),(172,p 0x2d6b264210)] ?_
  decide +kernel

end Pure14L118
