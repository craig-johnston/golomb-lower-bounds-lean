import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36300 : Forces 14 118 11 [1,4,0,9,0,7,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step36301 : Forces 14 118 11 [1,4,10,9,0,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730f1ca40c51852882942),(1,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step36302 : Forces 14 118 11 [1,4,0,9,10,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step68801 : Forces 14 118 12 [1,4,0,9,0,7,10,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115193 : Forces 14 118 13 [1,4,11,9,0,7,10,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115194 : Forces 14 118 13 [1,4,11,9,12,7,10,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step115195 : Forces 14 118 13 [1,4,11,9,0,7,10,12,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step115196 : Forces 14 118 13 [1,4,11,9,0,7,10,0,3,12,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115197 : Forces 14 118 13 [1,4,11,9,0,7,10,0,3,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step68802 : Forces 14 118 12 [1,4,11,9,0,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115194⟩, True.intro⟩, True.intro⟩, step115195⟩, True.intro⟩, step115196⟩, step115197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68803 : Forces 14 118 12 [1,4,0,9,11,7,10,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step115198 : Forces 14 118 13 [1,4,0,9,0,7,10,11,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115199 : Forces 14 118 13 [1,4,12,9,0,7,10,11,3,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step115200 : Forces 14 118 13 [1,4,0,9,12,7,10,11,3,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step115201 : Forces 14 118 13 [1,4,0,9,0,7,10,11,3,12,0,6,2] [] Required := by
  refine priced 10003 [(80,p 0x6cd5a86ad2356826394834618830c2),(16,p 0x6cd5a86ad22d6826394834618830c2),(605,p 0x6cd5a86ad22d6822394834518828c2),(127,p 0x366ad431691e31482c418820c2),(159,p 0x3662d42d691e294824418820c2),(32,p 0x356b1a294824418820c2),(255,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step151335 : Forces 14 118 14 [1,4,0,9,0,7,10,11,3,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151336 : Forces 14 118 14 [1,4,13,9,0,7,10,11,3,0,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step151337 : Forces 14 118 14 [1,4,0,9,13,7,10,11,3,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step151338 : Forces 14 118 14 [1,4,0,9,0,7,10,11,3,13,12,6,2] [] Required := by
  refine collision 5 9 9 12 31 ?_
  decide +kernel

theorem step115202 : Forces 14 118 13 [1,4,0,9,0,7,10,11,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step151335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151336⟩, True.intro⟩, step151337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68804 : Forces 14 118 12 [1,4,0,9,0,7,10,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115199⟩, True.intro⟩, step115200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115201⟩, step115202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68805 : Forces 14 118 12 [1,4,0,9,0,7,10,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad435692e520e290622394834518828c2),(334,p 0x366ad435692e520e250622394834518828c2),(333,p 0x366ad435692e520e25061e31482c518828c2)] ?_
  decide +kernel

theorem step68806 : Forces 14 118 12 [1,4,0,9,0,7,10,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36303 : Forces 14 118 11 [1,4,0,9,0,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68802⟩, True.intro⟩, step68803⟩, True.intro⟩, True.intro⟩, step68804⟩, True.intro⟩, step68805⟩, step68806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68807 : Forces 14 118 12 [1,4,0,9,0,7,0,10,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step68808 : Forces 14 118 12 [1,4,11,9,0,7,0,10,3,0,0,6,2] [] Required := by
  refine priced 9997 [(169,p 0x36d9aa48d520a9273131ca40c51862883142),(339,p 0x36d9aa48b520992730f18a40c51852882942),(1017,p 0x6d7294914a41320e61a3148),(170,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step68809 : Forces 14 118 12 [1,4,0,9,11,7,0,10,3,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step68810 : Forces 14 118 12 [1,4,0,9,0,7,11,10,3,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb25a9229481e314824418820c2),(833,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68811 : Forces 14 118 12 [1,4,0,9,0,7,0,10,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step115203 : Forces 14 118 13 [1,4,0,9,0,7,0,10,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115204 : Forces 14 118 13 [1,4,12,9,0,7,0,10,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step115205 : Forces 14 118 13 [1,4,0,9,12,7,0,10,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step115206 : Forces 14 118 13 [1,4,0,9,0,7,12,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step115207 : Forces 14 118 13 [1,4,0,9,0,7,0,10,3,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68812 : Forces 14 118 12 [1,4,0,9,0,7,0,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115204⟩, True.intro⟩, step115205⟩, True.intro⟩, step115206⟩, True.intro⟩, True.intro⟩, step115207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36304 : Forces 14 118 11 [1,4,0,9,0,7,0,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68808⟩, True.intro⟩, step68809⟩, True.intro⟩, step68810⟩, True.intro⟩, True.intro⟩, step68811⟩, step68812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36305 : Forces 14 118 11 [1,4,0,9,0,7,0,0,3,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step68813 : Forces 14 118 12 [1,4,0,9,0,7,0,0,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68814 : Forces 14 118 12 [1,4,11,9,0,7,0,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step68815 : Forces 14 118 12 [1,4,0,9,11,7,0,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step68816 : Forces 14 118 12 [1,4,0,9,0,7,11,0,3,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step115208 : Forces 14 118 13 [1,4,0,9,0,7,0,11,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115209 : Forces 14 118 13 [1,4,12,9,0,7,0,11,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step115210 : Forces 14 118 13 [1,4,0,9,12,7,0,11,3,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step151339 : Forces 14 118 14 [1,4,0,9,0,7,12,11,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151340 : Forces 14 118 14 [1,4,13,9,0,7,12,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step177916 : Forces 14 118 16 [1,4,0,9,13,7,12,11,3,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177917 : Forces 14 118 16 [1,4,15,9,13,7,12,11,3,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step177918 : Forces 14 118 16 [1,4,0,9,13,7,12,11,3,15,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step168826 : Forces 14 118 15 [1,4,0,9,13,7,12,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step177916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151341 : Forces 14 118 14 [1,4,0,9,13,7,12,11,3,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step168826
  decide +kernel

theorem step151342 : Forces 14 118 14 [1,4,0,9,0,7,12,11,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115211 : Forces 14 118 13 [1,4,0,9,0,7,12,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151340⟩, True.intro⟩, step151341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115212 : Forces 14 118 13 [1,4,0,9,0,7,0,11,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68817 : Forces 14 118 12 [1,4,0,9,0,7,0,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115209⟩, True.intro⟩, step115210⟩, True.intro⟩, step115211⟩, True.intro⟩, True.intro⟩, step115212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68818 : Forces 14 118 12 [1,4,0,9,0,7,0,0,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36306 : Forces 14 118 11 [1,4,0,9,0,7,0,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68814⟩, True.intro⟩, step68815⟩, True.intro⟩, step68816⟩, step68817⟩, True.intro⟩, step68818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19241 : Forces 14 118 10 [1,4,0,9,0,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36301⟩, True.intro⟩, step36302⟩, True.intro⟩, step36303⟩, step36304⟩, True.intro⟩, step36305⟩, step36306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36307 : Forces 14 118 11 [1,4,0,0,9,7,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step36308 : Forces 14 118 11 [1,4,10,0,9,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(714,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step36309 : Forces 14 118 11 [1,4,0,10,9,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step68819 : Forces 14 118 12 [1,4,0,0,9,7,10,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step68820 : Forces 14 118 12 [1,4,11,0,9,7,10,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step68821 : Forces 14 118 12 [1,4,0,11,9,7,10,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step68822 : Forces 14 118 12 [1,4,0,0,9,7,10,11,3,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step68823 : Forces 14 118 12 [1,4,0,0,9,7,10,0,3,11,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0x366ad435692e520e250612828f34518828c2),(435,p 0x366ad435692e520e250610828f34518828c2),(434,p 0x356b1284091c318818c2)] ?_
  decide +kernel

theorem step68824 : Forces 14 118 12 [1,4,0,0,9,7,10,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36310 : Forces 14 118 11 [1,4,0,0,9,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68820⟩, step68821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68822⟩, True.intro⟩, step68823⟩, step68824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36311 : Forces 14 118 11 [1,4,0,0,9,7,0,10,3,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x1b54a52498e730b1c318818c2)] ?_
  decide +kernel

theorem step36312 : Forces 14 118 11 [1,4,0,0,9,7,0,0,3,10,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x6cd5a86ad26d528e612728f34618830c2),(625,p 0x6cd5a86ad25d524e610728f34518828c2),(417,p 0x356b2678e73091c318818c2)] ?_
  decide +kernel

theorem step36313 : Forces 14 118 11 [1,4,0,0,9,7,0,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step19242 : Forces 14 118 10 [1,4,0,0,9,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36308⟩, step36309⟩, True.intro⟩, True.intro⟩, step36310⟩, step36311⟩, True.intro⟩, step36312⟩, step36313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36314 : Forces 14 118 11 [1,4,0,0,0,7,9,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step68825 : Forces 14 118 12 [1,4,10,0,0,7,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step115213 : Forces 14 118 13 [1,4,10,11,0,7,9,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115214 : Forces 14 118 13 [1,4,10,11,12,7,9,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step115215 : Forces 14 118 13 [1,4,10,11,0,7,9,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115216 : Forces 14 118 13 [1,4,10,11,0,7,9,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115217 : Forces 14 118 13 [1,4,10,11,0,7,9,0,3,0,12,6,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830f1ca40c51852882942),(1333,p 0x2a52924c841c314a),(667,p 0xa94a489420294a)] ?_
  decide +kernel

theorem step68826 : Forces 14 118 12 [1,4,10,11,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115214⟩, True.intro⟩, True.intro⟩, step115215⟩, True.intro⟩, step115216⟩, step115217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68827 : Forces 14 118 12 [1,4,10,0,11,7,9,0,3,0,0,6,2] [] Required := by
  refine priced 10004 [(167,p 0x36d9aa497290714830941478e41862083102),(333,p 0x36d9aa497290714830941478c41862083102),(167,p 0x36d9aa495290712830941478c41862083102),(1166,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step68828 : Forces 14 118 12 [1,4,10,0,0,7,9,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68829 : Forces 14 118 12 [1,4,10,0,0,7,9,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step68830 : Forces 14 118 12 [1,4,10,0,0,7,9,0,3,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4894206922106)] ?_
  decide +kernel

theorem step36315 : Forces 14 118 11 [1,4,10,0,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68826⟩, step68827⟩, True.intro⟩, True.intro⟩, step68828⟩, True.intro⟩, step68829⟩, step68830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68831 : Forces 14 118 12 [1,4,0,10,0,7,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68832 : Forces 14 118 12 [1,4,11,10,0,7,9,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68833 : Forces 14 118 12 [1,4,0,10,11,7,9,0,3,0,0,6,2] [] Required := by
  refine priced 9993 [(169,p 0x36d9aa49b2d071483094144a083c718838c2),(339,p 0x1b6cd524b9483894184a0a34618830c2),(339,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68834 : Forces 14 118 12 [1,4,0,10,0,7,9,11,3,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d5205a8e294626414834618830c2),(1000,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68835 : Forces 14 118 12 [1,4,0,10,0,7,9,0,3,11,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step115218 : Forces 14 118 13 [1,4,0,10,0,7,9,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115219 : Forces 14 118 13 [1,4,12,10,0,7,9,0,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step115220 : Forces 14 118 13 [1,4,0,10,12,7,9,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step151343 : Forces 14 118 14 [1,4,0,10,0,7,9,12,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151344 : Forces 14 118 14 [1,4,13,10,0,7,9,12,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step151345 : Forces 14 118 14 [1,4,0,10,13,7,9,12,3,0,11,6,2] [] Required := by
  refine priced 51 [(3,p 0x1b35491aa40b51c528c3c618830c2),(2,p 0x2e529224418820c2)] ?_
  decide +kernel

theorem step151346 : Forces 14 118 14 [1,4,0,10,0,7,9,12,3,13,11,6,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step115221 : Forces 14 118 13 [1,4,0,10,0,7,9,12,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151344⟩, True.intro⟩, step151345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115222 : Forces 14 118 13 [1,4,0,10,0,7,9,0,3,12,11,6,2] [] Required := by
  refine priced 9998 [(385,p 0x2a520e25061e39482c418820c2),(384,p 0x264a0e25061e39482c418820c2),(769,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step68836 : Forces 14 118 12 [1,4,0,10,0,7,9,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115219⟩, True.intro⟩, step115220⟩, True.intro⟩, True.intro⟩, step115221⟩, True.intro⟩, step115222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36316 : Forces 14 118 11 [1,4,0,10,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68832⟩, True.intro⟩, step68833⟩, True.intro⟩, True.intro⟩, step68834⟩, True.intro⟩, step68835⟩, step68836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68837 : Forces 14 118 12 [1,4,0,0,10,7,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step68838 : Forces 14 118 12 [1,4,11,0,10,7,9,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68839 : Forces 14 118 12 [1,4,0,11,10,7,9,0,3,0,0,6,2] [] Required := by
  refine priced 9993 [(169,p 0x36d9aa49b2d071483094144a083c718838c2),(339,p 0x1b6cd524b9483894184a0a34618830c2),(339,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68840 : Forces 14 118 12 [1,4,0,0,10,7,9,11,3,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step68841 : Forces 14 118 12 [1,4,0,0,10,7,9,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(282,p 0x366ad435692e520e290612828f34618830c2),(281,p 0x366ad435692e520e290612828f34518828c2),(423,p 0x1b356a1ab495250712830d2c418820c2),(282,p 0x316b1084091c318818c2)] ?_
  decide +kernel

theorem step68842 : Forces 14 118 12 [1,4,0,0,10,7,9,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step36317 : Forces 14 118 11 [1,4,0,0,10,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68838⟩, step68839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68840⟩, True.intro⟩, step68841⟩, step68842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36318 : Forces 14 118 11 [1,4,0,0,0,7,9,10,3,0,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36319 : Forces 14 118 11 [1,4,0,0,0,7,9,0,3,10,0,6,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36320 : Forces 14 118 11 [1,4,0,0,0,7,9,0,3,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step19243 : Forces 14 118 10 [1,4,0,0,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36315⟩, step36316⟩, step36317⟩, True.intro⟩, True.intro⟩, step36318⟩, True.intro⟩, step36319⟩, step36320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36321 : Forces 14 118 11 [1,4,0,0,0,7,0,9,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68843 : Forces 14 118 12 [1,4,10,0,0,7,0,9,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step68844 : Forces 14 118 12 [1,4,10,11,0,7,0,9,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d5294914a4131ce61a2948),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step68845 : Forces 14 118 12 [1,4,10,0,11,7,0,9,3,0,0,6,2] [] Required := by
  refine priced 9999 [(652,p 0x36d9aa48d520a94730939478c41862083102),(218,p 0xdaa52924473982108),(217,p 0xcaa52923c73982108),(1087,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step68846 : Forces 14 118 12 [1,4,10,0,0,7,11,9,3,0,0,6,2] [] Required := by
  refine priced 9999 [(526,p 0x36d9aa48d520528e29462678c41862083102),(527,p 0xdae529229481a58841842082102),(526,p 0x1b294a1a2108)] ?_
  decide +kernel

theorem step68847 : Forces 14 118 12 [1,4,10,0,0,7,0,9,3,11,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step68848 : Forces 14 118 12 [1,4,10,0,0,7,0,9,3,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923c73986922106)] ?_
  decide +kernel

theorem step36322 : Forces 14 118 11 [1,4,10,0,0,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68844⟩, step68845⟩, True.intro⟩, step68846⟩, True.intro⟩, True.intro⟩, step68847⟩, step68848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68849 : Forces 14 118 12 [1,4,0,10,0,7,0,9,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step68850 : Forces 14 118 12 [1,4,11,10,0,7,0,9,3,0,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x36d9aa48d520a9473131ca40c51862883142),(333,p 0x6d72d4914a4131ce61a2948),(667,p 0x36a94a4931ce61a2948),(333,p 0x5ad6)] ?_
  decide +kernel

theorem step68851 : Forces 14 118 12 [1,4,0,10,11,7,0,9,3,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step68852 : Forces 14 118 12 [1,4,0,10,0,7,11,9,3,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d5205a8e294626414834618830c2),(1000,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68853 : Forces 14 118 12 [1,4,0,10,0,7,0,9,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step151347 : Forces 14 118 14 [1,4,0,10,0,7,0,9,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151348 : Forces 14 118 14 [1,4,13,10,0,7,0,9,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168827 : Forces 14 118 15 [1,4,0,10,13,7,0,9,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168828 : Forces 14 118 15 [1,4,14,10,13,7,0,9,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168829 : Forces 14 118 15 [1,4,0,10,13,7,14,9,3,0,11,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step168830 : Forces 14 118 15 [1,4,0,10,13,7,0,9,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151349 : Forces 14 118 14 [1,4,0,10,13,7,0,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168829⟩, True.intro⟩, True.intro⟩, step168830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168831 : Forces 14 118 15 [1,4,0,10,0,7,13,9,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168832 : Forces 14 118 15 [1,4,14,10,0,7,13,9,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step177919 : Forces 14 118 16 [1,4,0,10,14,7,13,9,3,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177920 : Forces 14 118 16 [1,4,15,10,14,7,13,9,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step177921 : Forces 14 118 16 [1,4,0,10,14,7,13,9,3,15,11,6,2] [] Required := by
  refine collision 4 7 9 13 34 ?_
  decide +kernel

theorem step168833 : Forces 14 118 15 [1,4,0,10,14,7,13,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step177919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168834 : Forces 14 118 15 [1,4,0,10,0,7,13,9,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151350 : Forces 14 118 14 [1,4,0,10,0,7,13,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168832⟩, True.intro⟩, step168833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151351 : Forces 14 118 14 [1,4,0,10,0,7,0,9,3,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115223 : Forces 14 118 13 [1,4,0,10,0,7,0,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151348⟩, True.intro⟩, step151349⟩, True.intro⟩, step151350⟩, True.intro⟩, True.intro⟩, step151351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68854 : Forces 14 118 12 [1,4,0,10,0,7,0,9,3,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step115223
  decide +kernel

theorem step36323 : Forces 14 118 11 [1,4,0,10,0,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68850⟩, True.intro⟩, step68851⟩, True.intro⟩, step68852⟩, True.intro⟩, True.intro⟩, step68853⟩, step68854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36324 : Forces 14 118 11 [1,4,0,0,10,7,0,9,3,0,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step36325 : Forces 14 118 11 [1,4,0,0,0,7,10,9,3,0,0,6,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36326 : Forces 14 118 11 [1,4,0,0,0,7,0,9,3,10,0,6,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68855 : Forces 14 118 12 [1,4,0,0,0,7,0,9,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68856 : Forces 14 118 12 [1,4,11,0,0,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step151352 : Forces 14 118 14 [1,4,0,11,0,7,0,9,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151353 : Forces 14 118 14 [1,4,13,11,0,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168835 : Forces 14 118 15 [1,4,0,11,13,7,0,9,3,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168836 : Forces 14 118 15 [1,4,14,11,13,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177922 : Forces 14 118 16 [1,4,0,11,13,7,14,9,3,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177923 : Forces 14 118 16 [1,4,15,11,13,7,14,9,3,0,10,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step177924 : Forces 14 118 16 [1,4,0,11,13,7,14,9,3,15,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step168837 : Forces 14 118 15 [1,4,0,11,13,7,14,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step177922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168838 : Forces 14 118 15 [1,4,0,11,13,7,0,9,3,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step151354 : Forces 14 118 14 [1,4,0,11,13,7,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step168835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168837⟩, True.intro⟩, True.intro⟩, step168838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168839 : Forces 14 118 15 [1,4,0,11,0,7,13,9,3,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168840 : Forces 14 118 15 [1,4,14,11,0,7,13,9,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168841 : Forces 14 118 15 [1,4,0,11,14,7,13,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step168842 : Forces 14 118 15 [1,4,0,11,0,7,13,9,3,14,10,6,2] [] Required := by
  refine collision 5 9 9 13 32 ?_
  decide +kernel

theorem step151355 : Forces 14 118 14 [1,4,0,11,0,7,13,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step168839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168840⟩, True.intro⟩, step168841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151356 : Forces 14 118 14 [1,4,0,11,0,7,0,9,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115224 : Forces 14 118 13 [1,4,0,11,0,7,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151353⟩, True.intro⟩, step151354⟩, True.intro⟩, step151355⟩, True.intro⟩, True.intro⟩, step151356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68857 : Forces 14 118 12 [1,4,0,11,0,7,0,9,3,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step115224
  decide +kernel

theorem step68858 : Forces 14 118 12 [1,4,0,0,11,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step68859 : Forces 14 118 12 [1,4,0,0,0,7,11,9,3,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step68860 : Forces 14 118 12 [1,4,0,0,0,7,0,9,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36327 : Forces 14 118 11 [1,4,0,0,0,7,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68856⟩, step68857⟩, step68858⟩, True.intro⟩, step68859⟩, True.intro⟩, True.intro⟩, step68860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19244 : Forces 14 118 10 [1,4,0,0,0,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36322⟩, step36323⟩, step36324⟩, True.intro⟩, step36325⟩, True.intro⟩, True.intro⟩, step36326⟩, step36327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19245 : Forces 14 118 10 [1,4,0,0,0,7,0,0,3,9,0,6,2] [] Required := by
  refine priced 9999 [(145,p 0xd9ab50d5a4caa51cc4cf34518828c2),(580,p 0xd9ab50d5a4baa49cc44f34518828c2),(289,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(145,p 0xe738529418c6)] ?_
  decide +kernel

end Pure14L118
