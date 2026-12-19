import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9994 : Forces 14 118 9 [1,4,0,0,0,6,0,0,3,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step9995 : Forces 14 118 9 [1,4,8,0,0,6,0,0,3,0,0,7,2] [] Required := by
  refine priced 10000 [(370,p 0xdb66a925d528e62678c41862083102),(124,p 0xdb66a9255324e61e68c41852082902),(123,p 0xdaa52924d31ce61a48841842082102),(1358,p 0x36a94a4933c73986922106),(741,p 0xbaa52924cf1ce6162108)] ?_
  decide +kernel

theorem step36092 : Forces 14 118 11 [1,4,0,8,0,6,0,0,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step36093 : Forces 14 118 11 [1,4,10,8,0,6,0,0,3,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730f1ca40c51852882942),(1,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step36094 : Forces 14 118 11 [1,4,0,8,10,6,0,0,3,0,0,7,2] [] Required := by
  refine priced 5001 [(95,p 0x6db35492ea92730939449c83c618830c2),(355,p 0x6db35492ea92730839439c834518828c2),(24,p 0x36a94a4934c739839ca2c518828c2)] ?_
  decide +kernel

theorem step68432 : Forces 14 118 12 [1,4,0,8,0,6,10,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68433 : Forces 14 118 12 [1,4,11,8,0,6,10,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68434 : Forces 14 118 12 [1,4,0,8,11,6,10,0,3,0,0,7,2] [] Required := by
  refine priced 10000 [(182,p 0x36d9aa49729071283094144a083c718838c2),(727,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68435 : Forces 14 118 12 [1,4,0,8,0,6,10,11,3,0,0,7,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d5205a8e294626414834618830c2),(1000,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68436 : Forces 14 118 12 [1,4,0,8,0,6,10,0,3,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e29061e394834518828c2)] ?_
  decide +kernel

theorem step114793 : Forces 14 118 13 [1,4,0,8,0,6,10,0,3,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114794 : Forces 14 118 13 [1,4,12,8,0,6,10,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step114795 : Forces 14 118 13 [1,4,0,8,12,6,10,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step114796 : Forces 14 118 13 [1,4,0,8,0,6,10,12,3,0,11,7,2] [] Required := by
  refine priced 10003 [(278,p 0xd9aa48d5205a8e294626494834618830c2),(694,p 0x325a9229481e314824418820c2),(417,p 0x172d491e314824418820c2)] ?_
  decide +kernel

theorem step114797 : Forces 14 118 13 [1,4,0,8,0,6,10,0,3,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68437 : Forces 14 118 12 [1,4,0,8,0,6,10,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step114793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114794⟩, True.intro⟩, step114795⟩, True.intro⟩, True.intro⟩, step114796⟩, True.intro⟩, step114797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36095 : Forces 14 118 11 [1,4,0,8,0,6,10,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68433⟩, True.intro⟩, step68434⟩, True.intro⟩, True.intro⟩, step68435⟩, True.intro⟩, step68436⟩, step68437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68438 : Forces 14 118 12 [1,4,0,8,0,6,0,10,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step68439 : Forces 14 118 12 [1,4,11,8,0,6,0,10,3,0,0,7,2] [] Required := by
  refine priced 10001 [(435,p 0x36d9aa48d520a94731320a40c51862883142),(145,p 0x6db2d4914a41320e61a3148),(724,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step68440 : Forces 14 118 12 [1,4,0,8,11,6,0,10,3,0,0,7,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step68441 : Forces 14 118 12 [1,4,0,8,0,6,11,10,3,0,0,7,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d5205a8e294626414834618830c2),(1000,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68442 : Forces 14 118 12 [1,4,0,8,0,6,0,10,3,11,0,7,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step114798 : Forces 14 118 13 [1,4,0,8,0,6,0,10,3,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114799 : Forces 14 118 13 [1,4,12,8,0,6,0,10,3,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step114800 : Forces 14 118 13 [1,4,0,8,12,6,0,10,3,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step114801 : Forces 14 118 13 [1,4,0,8,0,6,12,10,3,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step114802 : Forces 14 118 13 [1,4,0,8,0,6,0,10,3,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68443 : Forces 14 118 12 [1,4,0,8,0,6,0,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step114798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114799⟩, True.intro⟩, step114800⟩, True.intro⟩, step114801⟩, True.intro⟩, True.intro⟩, step114802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36096 : Forces 14 118 11 [1,4,0,8,0,6,0,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68439⟩, True.intro⟩, step68440⟩, True.intro⟩, step68441⟩, True.intro⟩, True.intro⟩, step68442⟩, step68443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36097 : Forces 14 118 11 [1,4,0,8,0,6,0,0,3,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step68444 : Forces 14 118 12 [1,4,0,8,0,6,0,0,3,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68445 : Forces 14 118 12 [1,4,11,8,0,6,0,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step68446 : Forces 14 118 12 [1,4,0,8,11,6,0,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step68447 : Forces 14 118 12 [1,4,0,8,0,6,11,0,3,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step114803 : Forces 14 118 13 [1,4,0,8,0,6,0,11,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114804 : Forces 14 118 13 [1,4,12,8,0,6,0,11,3,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114805 : Forces 14 118 13 [1,4,0,8,12,6,0,11,3,0,10,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step114806 : Forces 14 118 13 [1,4,0,8,0,6,12,11,3,0,10,7,2] [] Required := by
  refine priced 10003 [(278,p 0xd9aa48d5205a8e294626494834618830c2),(278,p 0x325a9229481e314824418820c2),(833,p 0x2e5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step114807 : Forces 14 118 13 [1,4,0,8,0,6,0,11,3,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68448 : Forces 14 118 12 [1,4,0,8,0,6,0,11,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114804⟩, True.intro⟩, step114805⟩, True.intro⟩, step114806⟩, True.intro⟩, True.intro⟩, step114807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68449 : Forces 14 118 12 [1,4,0,8,0,6,0,0,3,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36098 : Forces 14 118 11 [1,4,0,8,0,6,0,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step68444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68445⟩, True.intro⟩, step68446⟩, True.intro⟩, step68447⟩, step68448⟩, True.intro⟩, step68449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19111 : Forces 14 118 10 [1,4,0,8,0,6,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36093⟩, True.intro⟩, step36094⟩, True.intro⟩, step36095⟩, step36096⟩, True.intro⟩, step36097⟩, step36098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9996 : Forces 14 118 9 [1,4,0,8,0,6,0,0,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19111
  decide +kernel

theorem step9997 : Forces 14 118 9 [1,4,0,0,8,6,0,0,3,0,0,7,2] [] Required := by
  refine priced 9998 [(208,p 0xdb66a925d524e612728f34618830c2),(625,p 0xdb66a925d524e612728f34518828c2),(417,p 0x6d529492678e73091c318818c2),(417,p 0x5ad6)] ?_
  decide +kernel

theorem step36099 : Forces 14 118 11 [1,4,0,0,0,6,8,0,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step36100 : Forces 14 118 11 [1,4,10,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step68450 : Forces 14 118 12 [1,4,0,10,0,6,8,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114808 : Forces 14 118 13 [1,4,11,10,0,6,8,0,3,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step114809 : Forces 14 118 13 [1,4,11,10,12,6,8,0,3,0,0,7,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step114810 : Forces 14 118 13 [1,4,11,10,0,6,8,12,3,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step114811 : Forces 14 118 13 [1,4,11,10,0,6,8,0,3,12,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step114812 : Forces 14 118 13 [1,4,11,10,0,6,8,0,3,0,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step68451 : Forces 14 118 12 [1,4,11,10,0,6,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step114808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114809⟩, True.intro⟩, True.intro⟩, step114810⟩, True.intro⟩, step114811⟩, step114812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68452 : Forces 14 118 12 [1,4,0,10,11,6,8,0,3,0,0,7,2] [] Required := by
  refine priced 10002 [(97,p 0x36d9aa49b2d071483094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c618830c2),(583,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68453 : Forces 14 118 12 [1,4,0,10,0,6,8,11,3,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step68454 : Forces 14 118 12 [1,4,0,10,0,6,8,0,3,11,0,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step114813 : Forces 14 118 13 [1,4,0,10,0,6,8,0,3,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step151129 : Forces 14 118 14 [1,4,12,10,0,6,8,0,3,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step151130 : Forces 14 118 14 [1,4,12,10,13,6,8,0,3,0,11,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151131 : Forces 14 118 14 [1,4,12,10,0,6,8,13,3,0,11,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step151132 : Forces 14 118 14 [1,4,12,10,0,6,8,0,3,13,11,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step114814 : Forces 14 118 13 [1,4,12,10,0,6,8,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step151129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151130⟩, True.intro⟩, True.intro⟩, step151131⟩, True.intro⟩, step151132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114815 : Forces 14 118 13 [1,4,0,10,12,6,8,0,3,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step114816 : Forces 14 118 13 [1,4,0,10,0,6,8,12,3,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step114817 : Forces 14 118 13 [1,4,0,10,0,6,8,0,3,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68455 : Forces 14 118 12 [1,4,0,10,0,6,8,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step114813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114814⟩, True.intro⟩, step114815⟩, True.intro⟩, True.intro⟩, step114816⟩, True.intro⟩, step114817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36101 : Forces 14 118 11 [1,4,0,10,0,6,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68451⟩, True.intro⟩, step68452⟩, True.intro⟩, True.intro⟩, step68453⟩, True.intro⟩, step68454⟩, step68455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36102 : Forces 14 118 11 [1,4,0,0,10,6,8,0,3,0,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x6db35492e520e290612828f34618830c2),(1,p 0x6db35492e520e250612828f34518828c2),(1,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step36103 : Forces 14 118 11 [1,4,0,0,0,6,8,10,3,0,0,7,2] [] Required := by
  refine priced 10003 [(260,p 0x6db35491aa40d51c5a8c5533c618830c2),(649,p 0x1b6ca52452903cd24418820c2),(260,p 0x1b54a52452903cd24418820c2),(389,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step36104 : Forces 14 118 11 [1,4,0,0,0,6,8,0,3,10,0,7,2] [] Required := by
  refine priced 100 [(6,p 0x6cd5a86ad25ca41c520c44f34518828c2),(2,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(1,p 0xc5ac314a1c318818c2)] ?_
  decide +kernel

theorem step68456 : Forces 14 118 12 [1,4,0,0,0,6,8,0,3,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step114818 : Forces 14 118 13 [1,4,11,0,0,6,8,0,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step151133 : Forces 14 118 14 [1,4,11,12,0,6,8,0,3,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step151134 : Forces 14 118 14 [1,4,11,12,13,6,8,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step151135 : Forces 14 118 14 [1,4,11,12,0,6,8,13,3,0,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step151136 : Forces 14 118 14 [1,4,11,12,0,6,8,0,3,13,10,7,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step114819 : Forces 14 118 13 [1,4,11,12,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step151133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151134⟩, True.intro⟩, True.intro⟩, step151135⟩, True.intro⟩, step151136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114820 : Forces 14 118 13 [1,4,11,0,12,6,8,0,3,0,10,7,2] [] Required := by
  refine priced 5003 [(278,p 0xd9aa495290712830941478e41862083102),(1111,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step114821 : Forces 14 118 13 [1,4,11,0,0,6,8,12,3,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step114822 : Forces 14 118 13 [1,4,11,0,0,6,8,0,3,12,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step68457 : Forces 14 118 12 [1,4,11,0,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114819⟩, step114820⟩, True.intro⟩, True.intro⟩, step114821⟩, True.intro⟩, step114822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114823 : Forces 14 118 13 [1,4,0,11,0,6,8,0,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114824 : Forces 14 118 13 [1,4,12,11,0,6,8,0,3,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114825 : Forces 14 118 13 [1,4,0,11,12,6,8,0,3,0,10,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd524b9483894184a0a34618830c2),(454,p 0x6cd524b9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step114826 : Forces 14 118 13 [1,4,0,11,0,6,8,12,3,0,10,7,2] [] Required := by
  refine priced 10003 [(278,p 0xd9aa48d5205a8e294626494834618830c2),(278,p 0x325a9229481e314824418820c2),(833,p 0x2e5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step114827 : Forces 14 118 13 [1,4,0,11,0,6,8,0,3,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68458 : Forces 14 118 12 [1,4,0,11,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114824⟩, True.intro⟩, step114825⟩, True.intro⟩, True.intro⟩, step114826⟩, True.intro⟩, step114827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68459 : Forces 14 118 12 [1,4,0,0,11,6,8,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step68460 : Forces 14 118 12 [1,4,0,0,0,6,8,11,3,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step68461 : Forces 14 118 12 [1,4,0,0,0,6,8,0,3,11,10,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step36105 : Forces 14 118 11 [1,4,0,0,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step68456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68457⟩, step68458⟩, step68459⟩, True.intro⟩, True.intro⟩, step68460⟩, True.intro⟩, step68461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19112 : Forces 14 118 10 [1,4,0,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36100⟩, step36101⟩, step36102⟩, True.intro⟩, True.intro⟩, step36103⟩, True.intro⟩, step36104⟩, step36105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9998 : Forces 14 118 9 [1,4,0,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19112
  decide +kernel

theorem step36106 : Forces 14 118 11 [1,4,0,0,0,6,0,8,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36107 : Forces 14 118 11 [1,4,10,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine priced 10005 [(541,p 0x6db35491aa41528e62678c41862083102),(270,p 0x6d72d4914a41324e61a58841842082102),(540,p 0xdaa52924473986922106),(271,p 0x5ad61ce7162108),(270,p 0x2d6b162108)] ?_
  decide +kernel

theorem step36108 : Forces 14 118 11 [1,4,0,10,0,6,0,8,3,0,0,7,2] [] Required := by
  refine priced 10001 [(87,p 0x6db35491aa41528e62649483c618830c2),(348,p 0x6db35491aa41528e626394834618830c2),(87,p 0x6db35491aa41524e626394834618830c2),(521,p 0x6d72d4914a41324e61a314824418820c2),(87,p 0x36a94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step36109 : Forces 14 118 11 [1,4,0,0,10,6,0,8,3,0,0,7,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step36110 : Forces 14 118 11 [1,4,0,0,0,6,10,8,3,0,0,7,2] [] Required := by
  refine priced 10003 [(260,p 0x6db35491aa40d51c5a8c5533c618830c2),(649,p 0x1b6ca52452903cd24418820c2),(260,p 0x1b54a52452903cd24418820c2),(389,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step36111 : Forces 14 118 11 [1,4,0,0,0,6,0,8,3,10,0,7,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step114828 : Forces 14 118 13 [1,4,0,0,0,6,0,8,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step114829 : Forces 14 118 13 [1,4,12,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step151137 : Forces 14 118 14 [1,4,0,12,0,6,0,8,3,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151138 : Forces 14 118 14 [1,4,13,12,0,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step151139 : Forces 14 118 14 [1,4,0,12,13,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step151140 : Forces 14 118 14 [1,4,0,12,0,6,13,8,3,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step151141 : Forces 14 118 14 [1,4,0,12,0,6,0,8,3,13,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114830 : Forces 14 118 13 [1,4,0,12,0,6,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step151137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151138⟩, True.intro⟩, step151139⟩, True.intro⟩, step151140⟩, True.intro⟩, True.intro⟩, step151141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114831 : Forces 14 118 13 [1,4,0,0,12,6,0,8,3,0,10,7,2] [] Required := by
  refine priced 10003 [(351,p 0x1b35491aa41528e612729134618830c2),(351,p 0x1b35491aa41524e612728f34618830c2),(526,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step114832 : Forces 14 118 13 [1,4,0,0,0,6,12,8,3,0,10,7,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40b51c528c4d134618830c2),(1429,p 0x2a52923491c318818c2)] ?_
  decide +kernel

theorem step114833 : Forces 14 118 13 [1,4,0,0,0,6,0,8,3,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68462 : Forces 14 118 12 [1,4,0,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114829⟩, step114830⟩, step114831⟩, True.intro⟩, step114832⟩, True.intro⟩, True.intro⟩, step114833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36112 : Forces 14 118 11 [1,4,0,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step68462
  decide +kernel

theorem step19113 : Forces 14 118 10 [1,4,0,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36107⟩, step36108⟩, step36109⟩, True.intro⟩, step36110⟩, True.intro⟩, True.intro⟩, step36111⟩, step36112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9999 : Forces 14 118 9 [1,4,0,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19113
  decide +kernel

theorem step10000 : Forces 14 118 9 [1,4,0,0,0,6,0,0,3,8,0,7,2] [] Required := by
  refine priced 10001 [(90,p 0xd9ab50d5a4dae51cc54f34618830c2),(90,p 0xd9ab50d5a4baa51cc44f34518828c2),(631,p 0xd9ab50d5a4baa49cc44f34518828c2),(180,p 0xd9ab50d5a4aa649cc3cb24418820c2),(180,p 0x739c18c6)] ?_
  decide +kernel

theorem step36113 : Forces 14 118 11 [1,4,0,0,0,6,0,0,3,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36114 : Forces 14 118 11 [1,4,10,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step68463 : Forces 14 118 12 [1,4,0,10,0,6,0,0,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68464 : Forces 14 118 12 [1,4,11,10,0,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step68465 : Forces 14 118 12 [1,4,0,10,11,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step68466 : Forces 14 118 12 [1,4,0,10,0,6,11,0,3,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step114834 : Forces 14 118 13 [1,4,0,10,0,6,0,11,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114835 : Forces 14 118 13 [1,4,12,10,0,6,0,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114836 : Forces 14 118 13 [1,4,0,10,12,6,0,11,3,0,8,7,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d520b94730939449c834618830c2),(500,p 0xd9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step151142 : Forces 14 118 14 [1,4,0,10,0,6,12,11,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151143 : Forces 14 118 14 [1,4,13,10,0,6,12,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151144 : Forces 14 118 14 [1,4,0,10,13,6,12,11,3,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step151145 : Forces 14 118 14 [1,4,0,10,0,6,12,11,3,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step114837 : Forces 14 118 13 [1,4,0,10,0,6,12,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151143⟩, True.intro⟩, step151144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114838 : Forces 14 118 13 [1,4,0,10,0,6,0,11,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68467 : Forces 14 118 12 [1,4,0,10,0,6,0,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114835⟩, True.intro⟩, step114836⟩, True.intro⟩, step114837⟩, True.intro⟩, True.intro⟩, step114838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68468 : Forces 14 118 12 [1,4,0,10,0,6,0,0,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36115 : Forces 14 118 11 [1,4,0,10,0,6,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68464⟩, True.intro⟩, step68465⟩, True.intro⟩, step68466⟩, step68467⟩, True.intro⟩, step68468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68469 : Forces 14 118 12 [1,4,0,0,10,6,0,0,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step68470 : Forces 14 118 12 [1,4,11,0,10,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step68471 : Forces 14 118 12 [1,4,0,11,10,6,0,0,3,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step68472 : Forces 14 118 12 [1,4,0,0,10,6,11,0,3,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step68473 : Forces 14 118 12 [1,4,0,0,10,6,0,11,3,0,8,7,2] [] Required := by
  refine priced 10000 [(177,p 0x1b35491aa41728e612729134618830c2),(531,p 0x1b35491aa41524e612728f34618830c2),(442,p 0xa52888e73091c318818c2),(177,p 0xf1ce61218c6)] ?_
  decide +kernel

theorem step68474 : Forces 14 118 12 [1,4,0,0,10,6,0,0,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step36116 : Forces 14 118 11 [1,4,0,0,10,6,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68470⟩, step68471⟩, True.intro⟩, True.intro⟩, step68472⟩, step68473⟩, True.intro⟩, step68474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68475 : Forces 14 118 12 [1,4,0,0,0,6,10,0,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step68476 : Forces 14 118 12 [1,4,11,0,0,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114839 : Forces 14 118 13 [1,4,0,11,0,6,10,0,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114840 : Forces 14 118 13 [1,4,12,11,0,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151146 : Forces 14 118 14 [1,4,0,11,12,6,10,0,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151147 : Forces 14 118 14 [1,4,13,11,12,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151148 : Forces 14 118 14 [1,4,0,11,12,6,10,13,3,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step151149 : Forces 14 118 14 [1,4,0,11,12,6,10,0,3,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step114841 : Forces 14 118 13 [1,4,0,11,12,6,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151148⟩, True.intro⟩, step151149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114842 : Forces 14 118 13 [1,4,0,11,0,6,10,12,3,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114843 : Forces 14 118 13 [1,4,0,11,0,6,10,0,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68477 : Forces 14 118 12 [1,4,0,11,0,6,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114840⟩, True.intro⟩, step114841⟩, True.intro⟩, True.intro⟩, step114842⟩, True.intro⟩, step114843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68478 : Forces 14 118 12 [1,4,0,0,11,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step114844 : Forces 14 118 13 [1,4,0,0,0,6,10,11,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step114845 : Forces 14 118 13 [1,4,12,0,0,6,10,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151150 : Forces 14 118 14 [1,4,0,12,0,6,10,11,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151151 : Forces 14 118 14 [1,4,13,12,0,6,10,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151152 : Forces 14 118 14 [1,4,0,12,13,6,10,11,3,0,8,7,2] [] Required := by
  refine priced 10005 [(667,p 0x1b35491aa40b51c528c34618830c2),(2000,p 0x18c6)] ?_
  decide +kernel

theorem step151153 : Forces 14 118 14 [1,4,0,12,0,6,10,11,3,13,8,7,2] [] Required := by
  refine collision 5 9 9 13 30 ?_
  decide +kernel

theorem step114846 : Forces 14 118 13 [1,4,0,12,0,6,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151151⟩, True.intro⟩, step151152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114847 : Forces 14 118 13 [1,4,0,0,12,6,10,11,3,0,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5246a902d4714a31134618830c2),(1,p 0x14a5091c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step114848 : Forces 14 118 13 [1,4,0,0,0,6,10,11,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68479 : Forces 14 118 12 [1,4,0,0,0,6,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114845⟩, step114846⟩, step114847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68480 : Forces 14 118 12 [1,4,0,0,0,6,10,0,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step36117 : Forces 14 118 11 [1,4,0,0,0,6,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68476⟩, step68477⟩, step68478⟩, True.intro⟩, True.intro⟩, step68479⟩, True.intro⟩, step68480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68481 : Forces 14 118 12 [1,4,0,0,0,6,0,10,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68482 : Forces 14 118 12 [1,4,11,0,0,6,0,10,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114849 : Forces 14 118 13 [1,4,0,11,0,6,0,10,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114850 : Forces 14 118 13 [1,4,12,11,0,6,0,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114851 : Forces 14 118 13 [1,4,0,11,12,6,0,10,3,0,8,7,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step168693 : Forces 14 118 15 [1,4,0,11,0,6,12,10,3,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168694 : Forces 14 118 15 [1,4,14,11,0,6,12,10,3,0,8,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step168695 : Forces 14 118 15 [1,4,0,11,14,6,12,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step168696 : Forces 14 118 15 [1,4,0,11,0,6,12,10,3,14,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151154 : Forces 14 118 14 [1,4,0,11,0,6,12,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step168693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168694⟩, True.intro⟩, step168695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114852 : Forces 14 118 13 [1,4,0,11,0,6,12,10,3,0,8,7,2] [] Required := by
  refine advance 7 9 ?_ step151154
  decide +kernel

theorem step114853 : Forces 14 118 13 [1,4,0,11,0,6,0,10,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68483 : Forces 14 118 12 [1,4,0,11,0,6,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114850⟩, True.intro⟩, step114851⟩, True.intro⟩, step114852⟩, True.intro⟩, True.intro⟩, step114853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68484 : Forces 14 118 12 [1,4,0,0,11,6,0,10,3,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step68485 : Forces 14 118 12 [1,4,0,0,0,6,11,10,3,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step68486 : Forces 14 118 12 [1,4,0,0,0,6,0,10,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36118 : Forces 14 118 11 [1,4,0,0,0,6,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68482⟩, step68483⟩, step68484⟩, True.intro⟩, step68485⟩, True.intro⟩, True.intro⟩, step68486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36119 : Forces 14 118 11 [1,4,0,0,0,6,0,0,3,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step19114 : Forces 14 118 10 [1,4,0,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step36113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36114⟩, step36115⟩, step36116⟩, True.intro⟩, step36117⟩, step36118⟩, True.intro⟩, step36119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10001 : Forces 14 118 9 [1,4,0,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step19114
  decide +kernel

theorem step4264 : Forces 14 118 8 [1,4,0,0,0,6,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step9994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9995⟩, step9996⟩, step9997⟩, True.intro⟩, step9998⟩, step9999⟩, True.intro⟩, step10000⟩, step10001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4265 : Forces 14 118 8 [1,4,0,0,0,0,6,0,3,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524b94839344f34518828c2),(2,p 0x6db6ca524a9283913cd24418820c2),(2,p 0x1b6ca528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10002 : Forces 14 118 9 [1,4,7,0,0,0,6,0,3,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c9a278c41852082902),(2,p 0x36db6529254941c89e68841842082102),(2,p 0xdb652944c841c79a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10003 : Forces 14 118 9 [1,4,7,8,0,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(80,p 0x1b6db354936520e4d31ca40c51862883142),(16,p 0x1b6db35492e520e4d31ca40c51862883142),(605,p 0x1b6db35492e520e4d11ca40c51852882942),(127,p 0x6db6cc524a9283933c62902946),(159,p 0x36db25a924c941c99e2948),(32,p 0x36daa52924c941c79a2948),(255,p 0x36d94a51321071e314a),(1401,p 0x6318)] ?_
  decide +kernel

theorem step10004 : Forces 14 118 9 [1,4,7,0,8,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 9999 [(357,p 0x1b6db35492e520e4c931478c41852082902),(357,p 0x1b6db35492e520e4c831478c41852082902),(357,p 0x1b6d72d49264a0e3c731458841842082102),(358,p 0x1b6d5294926420e3c63142108)] ?_
  decide +kernel

theorem step10005 : Forces 14 118 9 [1,4,7,0,0,8,6,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(238,p 0x1b6db35492e520e29062678e41862083102),(1072,p 0x1b6d72d49264a0e21061e58841842082102),(833,p 0x36caa529225081a2108),(119,p 0x36baa52922108162108),(357,p 0x1b5d52949162108),(119,p 0x36baa5292)] ?_
  decide +kernel

theorem step10006 : Forces 14 118 9 [1,4,7,0,0,0,6,8,3,0,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step10007 : Forces 14 118 9 [1,4,7,0,0,0,6,0,3,8,0,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step10008 : Forces 14 118 9 [1,4,7,0,0,0,6,0,3,0,8,0,2] [] Required := by
  refine priced 9999 [(112,p 0x1b358b366a925ca41c9a678c41852082902),(337,p 0x1b358b366a925ca41c9a268a41852082902),(1012,p 0x1b358b2e5a924c941c79e58841842082102),(337,p 0x6cd62cb94a49325071e6922106),(505,p 0x358c1e294a)] ?_
  decide +kernel

theorem step19115 : Forces 14 118 10 [1,4,7,0,0,0,6,0,3,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step19116 : Forces 14 118 10 [1,4,7,9,0,0,6,0,3,0,0,8,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step19117 : Forces 14 118 10 [1,4,7,0,9,0,6,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(435,p 0x6db35492e520e4c931478c41852082902),(435,p 0x6db35492a520e4c831468a41852082902),(217,p 0x6d72949264a0e3c731458841842082102),(109,p 0x1b54a524992838f18c5122106),(543,p 0xb5ac318c)] ?_
  decide +kernel

theorem step19118 : Forces 14 118 10 [1,4,7,0,0,9,6,0,3,0,0,8,2] [] Required := by
  refine priced 10000 [(1111,p 0x36b94a49325071e58841842082102),(1111,p 0xdaa52924c841c6922106),(2222,p 0xbaa52922108162108),(1112,p 0x294a)] ?_
  decide +kernel

theorem step19119 : Forces 14 118 10 [1,4,7,0,0,0,6,9,3,0,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step19120 : Forces 14 118 10 [1,4,7,0,0,0,6,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step19121 : Forces 14 118 10 [1,4,7,0,0,0,6,0,3,0,9,8,2] [] Required := by
  refine priced 10000 [(435,p 0x366a9254941c99e68a41852082902),(869,p 0x2e52924c941c79e58841842082102),(1739,p 0xa94a4894207962108)] ?_
  decide +kernel

theorem step10009 : Forces 14 118 9 [1,4,7,0,0,0,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step19115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19116⟩, step19117⟩, step19118⟩, True.intro⟩, step19119⟩, True.intro⟩, step19120⟩, step19121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4266 : Forces 14 118 8 [1,4,7,0,0,0,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step10002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10003⟩, step10004⟩, step10005⟩, True.intro⟩, step10006⟩, True.intro⟩, step10007⟩, step10008⟩, step10009⟩, True.intro⟩
  decide +kernel

theorem step4267 : Forces 14 118 8 [1,4,0,7,0,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 10002 [(317,p 0x36db66a925ca41c9a239482c518828c2),(318,p 0x36db66a9254a41c9a239482c518828c2),(159,p 0x36db66a9254a41c99e39482c518828c2),(396,p 0x36dae5a924c941c99e314824418820c2),(80,p 0x36daa52924c941c79a294824418820c2),(317,p 0x325ad6)] ?_
  decide +kernel

theorem step4268 : Forces 14 118 8 [1,4,0,0,7,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x36db66a925ca41c992628f34518828c2),(1,p 0x6cb5ac18c6)] ?_
  decide +kernel

end Pure14L118
