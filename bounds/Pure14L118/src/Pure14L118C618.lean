import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18475 : Forces 14 118 10 [1,7,0,0,0,3,0,0,5,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34788 : Forces 14 118 11 [1,7,9,0,0,3,0,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step66268 : Forces 14 118 12 [1,7,9,10,0,3,0,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step66269 : Forces 14 118 12 [1,7,9,10,11,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step112903 : Forces 14 118 13 [1,7,9,10,0,3,11,0,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step112904 : Forces 14 118 13 [1,7,9,10,12,3,11,0,5,0,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step112905 : Forces 14 118 13 [1,7,9,10,0,3,11,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112906 : Forces 14 118 13 [1,7,9,10,0,3,11,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112907 : Forces 14 118 13 [1,7,9,10,0,3,11,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66270 : Forces 14 118 12 [1,7,9,10,0,3,11,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112904⟩, True.intro⟩, True.intro⟩, step112905⟩, True.intro⟩, step112906⟩, step112907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66271 : Forces 14 118 12 [1,7,9,10,0,3,0,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step66272 : Forces 14 118 12 [1,7,9,10,0,3,0,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66273 : Forces 14 118 12 [1,7,9,10,0,3,0,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34789 : Forces 14 118 11 [1,7,9,10,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66269⟩, True.intro⟩, step66270⟩, step66271⟩, True.intro⟩, step66272⟩, step66273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34790 : Forces 14 118 11 [1,7,9,0,10,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 9998 [(714,p 0x6db35492ea94730939478c41862083102),(715,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step66274 : Forces 14 118 12 [1,7,9,0,0,3,10,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step112908 : Forces 14 118 13 [1,7,9,11,0,3,10,0,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step112909 : Forces 14 118 13 [1,7,9,11,12,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step112910 : Forces 14 118 13 [1,7,9,11,0,3,10,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112911 : Forces 14 118 13 [1,7,9,11,0,3,10,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112912 : Forces 14 118 13 [1,7,9,11,0,3,10,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66275 : Forces 14 118 12 [1,7,9,11,0,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112909⟩, True.intro⟩, True.intro⟩, step112910⟩, True.intro⟩, step112911⟩, step112912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66276 : Forces 14 118 12 [1,7,9,0,11,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x36d9aa497290714830941478e41862083102),(2,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step66277 : Forces 14 118 12 [1,7,9,0,0,3,10,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step66278 : Forces 14 118 12 [1,7,9,0,0,3,10,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66279 : Forces 14 118 12 [1,7,9,0,0,3,10,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34791 : Forces 14 118 11 [1,7,9,0,0,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66275⟩, step66276⟩, True.intro⟩, True.intro⟩, step66277⟩, True.intro⟩, step66278⟩, step66279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66280 : Forces 14 118 12 [1,7,9,0,0,3,0,10,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step112913 : Forces 14 118 13 [1,7,9,11,0,3,0,10,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112914 : Forces 14 118 13 [1,7,9,11,12,3,0,10,5,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step112915 : Forces 14 118 13 [1,7,9,11,0,3,12,10,5,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step112916 : Forces 14 118 13 [1,7,9,11,0,3,0,10,5,12,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112917 : Forces 14 118 13 [1,7,9,11,0,3,0,10,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66281 : Forces 14 118 12 [1,7,9,11,0,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112914⟩, True.intro⟩, step112915⟩, True.intro⟩, True.intro⟩, step112916⟩, step112917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66282 : Forces 14 118 12 [1,7,9,0,11,3,0,10,5,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step66283 : Forces 14 118 12 [1,7,9,0,0,3,11,10,5,0,0,4,2] [] Required := by
  refine priced 9998 [(370,p 0x36d9aa48c520528e29462678c41862083102),(371,p 0xdae529229481e68841842082102),(1481,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step66284 : Forces 14 118 12 [1,7,9,0,0,3,0,10,5,11,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66285 : Forces 14 118 12 [1,7,9,0,0,3,0,10,5,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34792 : Forces 14 118 11 [1,7,9,0,0,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66281⟩, step66282⟩, True.intro⟩, step66283⟩, True.intro⟩, True.intro⟩, step66284⟩, step66285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34793 : Forces 14 118 11 [1,7,9,0,0,3,0,0,5,10,0,4,2] [] Required := by
  refine priced 9999 [(169,p 0x6cd5a86ad26d528e62678e41862083102),(170,p 0x6cd5a86ad25d528e62678e41862083102),(169,p 0x6cd5a86ad25d528e62678c41862083102),(509,p 0x6cd5a86ad255324e61e68841842082102)] ?_
  decide +kernel

theorem step34794 : Forces 14 118 11 [1,7,9,0,0,3,0,0,5,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18476 : Forces 14 118 10 [1,7,9,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34789⟩, step34790⟩, True.intro⟩, step34791⟩, step34792⟩, True.intro⟩, step34793⟩, step34794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34795 : Forces 14 118 11 [1,7,0,9,0,3,0,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step66286 : Forces 14 118 12 [1,7,10,9,0,3,0,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step66287 : Forces 14 118 12 [1,7,10,9,11,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step112918 : Forces 14 118 13 [1,7,10,9,0,3,11,0,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step112919 : Forces 14 118 13 [1,7,10,9,12,3,11,0,5,0,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step112920 : Forces 14 118 13 [1,7,10,9,0,3,11,12,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step112921 : Forces 14 118 13 [1,7,10,9,0,3,11,0,5,12,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112922 : Forces 14 118 13 [1,7,10,9,0,3,11,0,5,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step66288 : Forces 14 118 12 [1,7,10,9,0,3,11,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112919⟩, True.intro⟩, True.intro⟩, step112920⟩, True.intro⟩, step112921⟩, step112922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112923 : Forces 14 118 13 [1,7,10,9,0,3,0,11,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112924 : Forces 14 118 13 [1,7,10,9,12,3,0,11,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step112925 : Forces 14 118 13 [1,7,10,9,0,3,12,11,5,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step112926 : Forces 14 118 13 [1,7,10,9,0,3,0,11,5,12,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112927 : Forces 14 118 13 [1,7,10,9,0,3,0,11,5,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step66289 : Forces 14 118 12 [1,7,10,9,0,3,0,11,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112924⟩, True.intro⟩, step112925⟩, True.intro⟩, True.intro⟩, step112926⟩, step112927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66290 : Forces 14 118 12 [1,7,10,9,0,3,0,0,5,11,0,4,2] [] Required := by
  refine priced 10000 [(519,p 0x366ad435692ea9473111ca40c51862883142),(130,p 0x6cd5a86ad255324e61e3148),(390,p 0x6cd5a85ad255324e61e3148),(130,p 0x6cd5a85ad255120e61e3148)] ?_
  decide +kernel

theorem step66291 : Forces 14 118 12 [1,7,10,9,0,3,0,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34796 : Forces 14 118 11 [1,7,10,9,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66287⟩, True.intro⟩, step66288⟩, step66289⟩, True.intro⟩, step66290⟩, step66291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34797 : Forces 14 118 11 [1,7,0,9,10,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 119 [(1,p 0x6db354932a94730939449c83c718838c2),(2,p 0x6db35492ea92730939441c834618830c2),(6,p 0x6db35492ea92730839439c834518828c2),(2,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step66292 : Forces 14 118 12 [1,7,0,9,0,3,10,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112928 : Forces 14 118 13 [1,7,11,9,0,3,10,0,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step112929 : Forces 14 118 13 [1,7,11,9,12,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step112930 : Forces 14 118 13 [1,7,11,9,0,3,10,12,5,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step112931 : Forces 14 118 13 [1,7,11,9,0,3,10,0,5,12,0,4,2] [] Required := by
  refine priced 10002 [(235,p 0x1b356a1ab49529071483111ca40c51862883142),(236,p 0x1b356a1ab495290712830f1ca40c51862883142),(823,p 0x366ad42d692a4a0e25061e3148)] ?_
  decide +kernel

theorem step112932 : Forces 14 118 13 [1,7,11,9,0,3,10,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step66293 : Forces 14 118 12 [1,7,11,9,0,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112929⟩, True.intro⟩, True.intro⟩, step112930⟩, True.intro⟩, step112931⟩, step112932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66294 : Forces 14 118 12 [1,7,0,9,11,3,10,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(53,p 0x36d9aa49729071483094144a083c718838c2),(210,p 0x36d9aa49729071483094144a083c618830c2),(53,p 0x36d9aa497290712830941442083c618830c2),(526,p 0x1b6cd524b948389418420a34518828c2),(53,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step66295 : Forces 14 118 12 [1,7,0,9,0,3,10,11,5,0,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66296 : Forces 14 118 12 [1,7,0,9,0,3,10,0,5,11,0,4,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step112933 : Forces 14 118 13 [1,7,0,9,0,3,10,0,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112934 : Forces 14 118 13 [1,7,12,9,0,3,10,0,5,0,11,4,2] [] Required := by
  refine priced 33 [(2,p 0x366a9254941c4a0c3c72903146),(1,p 0x366a9254941c4a0c3c72902946),(2,p 0x172949264a0e25061e3148)] ?_
  decide +kernel

theorem step112935 : Forces 14 118 13 [1,7,0,9,12,3,10,0,5,0,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112936 : Forces 14 118 13 [1,7,0,9,0,3,10,12,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step112937 : Forces 14 118 13 [1,7,0,9,0,3,10,0,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step66297 : Forces 14 118 12 [1,7,0,9,0,3,10,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step112933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112934⟩, True.intro⟩, step112935⟩, True.intro⟩, True.intro⟩, step112936⟩, True.intro⟩, step112937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34798 : Forces 14 118 11 [1,7,0,9,0,3,10,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66293⟩, True.intro⟩, step66294⟩, True.intro⟩, True.intro⟩, step66295⟩, True.intro⟩, step66296⟩, step66297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66298 : Forces 14 118 12 [1,7,0,9,0,3,0,10,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112938 : Forces 14 118 13 [1,7,11,9,0,3,0,10,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112939 : Forces 14 118 13 [1,7,11,9,12,3,0,10,5,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step112940 : Forces 14 118 13 [1,7,11,9,0,3,12,10,5,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step112941 : Forces 14 118 13 [1,7,11,9,0,3,0,10,5,12,0,4,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step112942 : Forces 14 118 13 [1,7,11,9,0,3,0,10,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step66299 : Forces 14 118 12 [1,7,11,9,0,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112939⟩, True.intro⟩, step112940⟩, True.intro⟩, True.intro⟩, step112941⟩, step112942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66300 : Forces 14 118 12 [1,7,0,9,11,3,0,10,5,0,0,4,2] [] Required := by
  refine priced 5002 [(238,p 0x36d9aa48d520a94730939449c83c618830c2),(159,p 0x36d9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step66301 : Forces 14 118 12 [1,7,0,9,0,3,11,10,5,0,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66302 : Forces 14 118 12 [1,7,0,9,0,3,0,10,5,11,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step66303 : Forces 14 118 12 [1,7,0,9,0,3,0,10,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step34799 : Forces 14 118 11 [1,7,0,9,0,3,0,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66299⟩, True.intro⟩, step66300⟩, True.intro⟩, step66301⟩, True.intro⟩, True.intro⟩, step66302⟩, step66303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34800 : Forces 14 118 11 [1,7,0,9,0,3,0,0,5,10,0,4,2] [] Required := by
  refine priced 204 [(1,p 0x6cd5a86ad26d528e626414834618830c2),(9,p 0x6cd5a86ad25d528e622394834618830c2),(2,p 0x6cd5a86ad255324e61e394824418820c2),(4,p 0x6cd5a85ad255324e61e314824418820c2),(8,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step66304 : Forces 14 118 12 [1,7,0,9,0,3,0,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step66305 : Forces 14 118 12 [1,7,11,9,0,3,0,0,5,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step66306 : Forces 14 118 12 [1,7,0,9,11,3,0,0,5,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step66307 : Forces 14 118 12 [1,7,0,9,0,3,11,0,5,0,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step66308 : Forces 14 118 12 [1,7,0,9,0,3,0,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step66309 : Forces 14 118 12 [1,7,0,9,0,3,0,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step34801 : Forces 14 118 11 [1,7,0,9,0,3,0,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step66304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66305⟩, True.intro⟩, step66306⟩, True.intro⟩, step66307⟩, step66308⟩, True.intro⟩, step66309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18477 : Forces 14 118 10 [1,7,0,9,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34796⟩, True.intro⟩, step34797⟩, True.intro⟩, step34798⟩, step34799⟩, True.intro⟩, step34800⟩, step34801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18478 : Forces 14 118 10 [1,7,0,0,9,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(270,p 0xdb66a926d528e61272913c618830c2),(271,p 0xdb66a925d324e612728f34518828c2),(270,p 0xdb66a9255324e610728f34418820c2),(540,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step34802 : Forces 14 118 11 [1,7,0,0,0,3,9,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step66310 : Forces 14 118 12 [1,7,10,0,0,3,9,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step150339 : Forces 14 118 14 [1,7,10,11,0,3,9,0,5,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150340 : Forces 14 118 14 [1,7,10,11,13,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step150341 : Forces 14 118 14 [1,7,10,11,0,3,9,13,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step150342 : Forces 14 118 14 [1,7,10,11,0,3,9,0,5,13,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150343 : Forces 14 118 14 [1,7,10,11,0,3,9,0,5,0,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112943 : Forces 14 118 13 [1,7,10,11,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step150339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150340⟩, True.intro⟩, True.intro⟩, step150341⟩, True.intro⟩, step150342⟩, step150343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66311 : Forces 14 118 12 [1,7,10,11,0,3,9,0,5,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step112943
  decide +kernel

theorem step66312 : Forces 14 118 12 [1,7,10,0,11,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x36d9aa497290714830941478e41862083102),(2,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step66313 : Forces 14 118 12 [1,7,10,0,0,3,9,11,5,0,0,4,2] [] Required := by
  refine priced 9998 [(370,p 0x36d9aa48c520528e29462678c41862083102),(371,p 0xdae529229481e68841842082102),(1481,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step66314 : Forces 14 118 12 [1,7,10,0,0,3,9,0,5,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062278c41842082102)] ?_
  decide +kernel

theorem step66315 : Forces 14 118 12 [1,7,10,0,0,3,9,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34803 : Forces 14 118 11 [1,7,10,0,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66311⟩, step66312⟩, True.intro⟩, True.intro⟩, step66313⟩, True.intro⟩, step66314⟩, step66315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66316 : Forces 14 118 12 [1,7,0,10,0,3,9,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150344 : Forces 14 118 14 [1,7,11,10,0,3,9,0,5,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150345 : Forces 14 118 14 [1,7,11,10,13,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step150346 : Forces 14 118 14 [1,7,11,10,0,3,9,13,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step150347 : Forces 14 118 14 [1,7,11,10,0,3,9,0,5,13,0,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step150348 : Forces 14 118 14 [1,7,11,10,0,3,9,0,5,0,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step112944 : Forces 14 118 13 [1,7,11,10,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step150344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150345⟩, True.intro⟩, True.intro⟩, step150346⟩, True.intro⟩, step150347⟩, step150348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66317 : Forces 14 118 12 [1,7,11,10,0,3,9,0,5,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step112944
  decide +kernel

theorem step66318 : Forces 14 118 12 [1,7,0,10,11,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(53,p 0x36d9aa49729071483094144a083c718838c2),(210,p 0x36d9aa49729071483094144a083c618830c2),(53,p 0x36d9aa497290712830941442083c618830c2),(526,p 0x1b6cd524b948389418420a34518828c2),(53,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step66319 : Forces 14 118 12 [1,7,0,10,0,3,9,11,5,0,0,4,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66320 : Forces 14 118 12 [1,7,0,10,0,3,9,0,5,11,0,4,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step66321 : Forces 14 118 12 [1,7,0,10,0,3,9,0,5,0,11,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1b35492a4a0e250622394834418820c2),(476,p 0x1b2d49264a0e25061e314824418820c2),(239,p 0x172949264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step34804 : Forces 14 118 11 [1,7,0,10,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66317⟩, True.intro⟩, step66318⟩, True.intro⟩, True.intro⟩, step66319⟩, True.intro⟩, step66320⟩, step66321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34805 : Forces 14 118 11 [1,7,0,0,10,3,9,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x6db35492e520e290612828f3c618830c2),(697,p 0x6db35492a4a0e250612828f34418820c2),(465,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step34806 : Forces 14 118 11 [1,7,0,0,0,3,9,10,5,0,0,4,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34807 : Forces 14 118 11 [1,7,0,0,0,3,9,0,5,10,0,4,2] [] Required := by
  refine priced 10000 [(88,p 0x6cd5a86ad25ca41c520c44f34518828c2),(531,p 0x6cd5a86ad254a41c520c44f34518828c2),(89,p 0x6cd5a86ad254a41c520c44f2c418820c2),(354,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(354,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step34808 : Forces 14 118 11 [1,7,0,0,0,3,9,0,5,0,10,4,2] [] Required := by
  refine priced 9999 [(323,p 0x366a9254941c4a0c44f34418820c2),(322,p 0x366a9254941c4a0c44f2c418820c2),(645,p 0x365a924c941c4a0c3cd24418820c2),(323,p 0xa5284a103491c318818c2),(322,p 0x842069218c6)] ?_
  decide +kernel

theorem step18479 : Forces 14 118 10 [1,7,0,0,0,3,9,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34803⟩, step34804⟩, step34805⟩, True.intro⟩, True.intro⟩, step34806⟩, True.intro⟩, step34807⟩, step34808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34809 : Forces 14 118 11 [1,7,0,0,0,3,0,9,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step66322 : Forces 14 118 12 [1,7,10,0,0,3,0,9,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step112945 : Forces 14 118 13 [1,7,10,11,0,3,0,9,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112946 : Forces 14 118 13 [1,7,10,11,12,3,0,9,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step112947 : Forces 14 118 13 [1,7,10,11,0,3,12,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step112948 : Forces 14 118 13 [1,7,10,11,0,3,0,9,5,12,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step112949 : Forces 14 118 13 [1,7,10,11,0,3,0,9,5,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step66323 : Forces 14 118 12 [1,7,10,11,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112946⟩, True.intro⟩, step112947⟩, True.intro⟩, True.intro⟩, step112948⟩, step112949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66324 : Forces 14 118 12 [1,7,10,0,11,3,0,9,5,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step66325 : Forces 14 118 12 [1,7,10,0,0,3,11,9,5,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step66326 : Forces 14 118 12 [1,7,10,0,0,3,0,9,5,11,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step66327 : Forces 14 118 12 [1,7,10,0,0,3,0,9,5,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34810 : Forces 14 118 11 [1,7,10,0,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66323⟩, step66324⟩, True.intro⟩, step66325⟩, True.intro⟩, True.intro⟩, step66326⟩, step66327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66328 : Forces 14 118 12 [1,7,0,10,0,3,0,9,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112950 : Forces 14 118 13 [1,7,11,10,0,3,0,9,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112951 : Forces 14 118 13 [1,7,11,10,12,3,0,9,5,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step112952 : Forces 14 118 13 [1,7,11,10,0,3,12,9,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step112953 : Forces 14 118 13 [1,7,11,10,0,3,0,9,5,12,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(1,p 0x1b356a1ab49524e61e3148)] ?_
  decide +kernel

theorem step112954 : Forces 14 118 13 [1,7,11,10,0,3,0,9,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step66329 : Forces 14 118 12 [1,7,11,10,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step112950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112951⟩, True.intro⟩, step112952⟩, True.intro⟩, True.intro⟩, step112953⟩, step112954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66330 : Forces 14 118 12 [1,7,0,10,11,3,0,9,5,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step66331 : Forces 14 118 12 [1,7,0,10,0,3,11,9,5,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step66332 : Forces 14 118 12 [1,7,0,10,0,3,0,9,5,11,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step112955 : Forces 14 118 13 [1,7,0,10,0,3,0,9,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150349 : Forces 14 118 14 [1,7,12,10,0,3,0,9,5,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step150350 : Forces 14 118 14 [1,7,12,10,13,3,0,9,5,0,11,4,2] [] Required := by
  refine priced 9997 [(769,p 0xd9aa48d520a92730939441c8),(257,p 0x39ce)] ?_
  decide +kernel

theorem step150351 : Forces 14 118 14 [1,7,12,10,0,3,13,9,5,0,11,4,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step150352 : Forces 14 118 14 [1,7,12,10,0,3,0,9,5,13,11,4,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step112956 : Forces 14 118 13 [1,7,12,10,0,3,0,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step150349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150350⟩, True.intro⟩, step150351⟩, True.intro⟩, True.intro⟩, step150352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112957 : Forces 14 118 13 [1,7,0,10,12,3,0,9,5,0,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112958 : Forces 14 118 13 [1,7,0,10,0,3,12,9,5,0,11,4,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112959 : Forces 14 118 13 [1,7,0,10,0,3,0,9,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step66333 : Forces 14 118 12 [1,7,0,10,0,3,0,9,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step112955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112956⟩, True.intro⟩, step112957⟩, True.intro⟩, step112958⟩, True.intro⟩, True.intro⟩, step112959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34811 : Forces 14 118 11 [1,7,0,10,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step66328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66329⟩, True.intro⟩, step66330⟩, True.intro⟩, step66331⟩, True.intro⟩, True.intro⟩, step66332⟩, step66333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34812 : Forces 14 118 11 [1,7,0,0,10,3,0,9,5,0,0,4,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34813 : Forces 14 118 11 [1,7,0,0,0,3,10,9,5,0,0,4,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34814 : Forces 14 118 11 [1,7,0,0,0,3,0,9,5,10,0,4,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34815 : Forces 14 118 11 [1,7,0,0,0,3,0,9,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step18480 : Forces 14 118 10 [1,7,0,0,0,3,0,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step34809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34810⟩, step34811⟩, step34812⟩, True.intro⟩, step34813⟩, True.intro⟩, True.intro⟩, step34814⟩, step34815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18481 : Forces 14 118 10 [1,7,0,0,0,3,0,0,5,9,0,4,2] [] Required := by
  refine priced 10003 [(128,p 0xd9ab50d5a4daa51cc54f3c618830c2),(128,p 0xd9ab50d5a4baa51cc4cf3c618830c2),(129,p 0xd9ab50d5a4baa51cc4cf34618830c2),(128,p 0xd9ab50d5a4baa51cc44f34618830c2),(513,p 0xd9ab50d5a4aa649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34816 : Forces 14 118 11 [1,7,0,0,0,3,0,0,5,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34817 : Forces 14 118 11 [1,7,10,0,0,3,0,0,5,0,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xb94a4933c73986922106),(1,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step66334 : Forces 14 118 12 [1,7,0,10,0,3,0,0,5,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step66335 : Forces 14 118 12 [1,7,11,10,0,3,0,0,5,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step66336 : Forces 14 118 12 [1,7,0,10,11,3,0,0,5,0,9,4,2] [] Required := by
  refine priced 98 [(1,p 0x1b354936a94730939441c834618830c2),(3,p 0x1b35492ea92730939441c834618830c2),(3,p 0x1b35492ea92730939439c834618830c2),(2,p 0x1b35492a992730739439c82c418820c2)] ?_
  decide +kernel

theorem step66337 : Forces 14 118 12 [1,7,0,10,0,3,11,0,5,0,9,4,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a4a0e250622394834418820c2),(666,p 0x1b2d49264a0e25061e314824418820c2),(667,p 0x10840529418c6)] ?_
  decide +kernel

theorem step112960 : Forces 14 118 13 [1,7,0,10,0,3,0,11,5,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112961 : Forces 14 118 13 [1,7,12,10,0,3,0,11,5,0,9,4,2] [] Required := by
  refine priced 9996 [(263,p 0xd9aa48d520a9473131ca40c51862883142),(526,p 0x366a9229482649cc3c62902946),(1579,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step112962 : Forces 14 118 13 [1,7,0,10,12,3,0,11,5,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112963 : Forces 14 118 13 [1,7,0,10,0,3,12,11,5,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112964 : Forces 14 118 13 [1,7,0,10,0,3,0,11,5,12,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step66338 : Forces 14 118 12 [1,7,0,10,0,3,0,11,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step112960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112961⟩, True.intro⟩, step112962⟩, True.intro⟩, step112963⟩, True.intro⟩, True.intro⟩, step112964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66339 : Forces 14 118 12 [1,7,0,10,0,3,0,0,5,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step34818 : Forces 14 118 11 [1,7,0,10,0,3,0,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step66334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66335⟩, True.intro⟩, step66336⟩, True.intro⟩, step66337⟩, step66338⟩, True.intro⟩, step66339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34819 : Forces 14 118 11 [1,7,0,0,10,3,0,0,5,0,9,4,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34820 : Forces 14 118 11 [1,7,0,0,0,3,10,0,5,0,9,4,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step34821 : Forces 14 118 11 [1,7,0,0,0,3,0,10,5,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step34822 : Forces 14 118 11 [1,7,0,0,0,3,0,0,5,10,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step18482 : Forces 14 118 10 [1,7,0,0,0,3,0,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step34816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34817⟩, step34818⟩, step34819⟩, True.intro⟩, step34820⟩, step34821⟩, True.intro⟩, step34822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9302 : Forces 14 118 9 [1,7,0,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step18475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18476⟩, step18477⟩, step18478⟩, True.intro⟩, step18479⟩, step18480⟩, True.intro⟩, step18481⟩, step18482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3883 : Forces 14 118 8 [1,7,0,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9302
  decide +kernel

theorem step3884 : Forces 14 118 8 [1,0,7,0,0,3,0,0,5,0,0,4,2] [] Required := by
  refine priced 50 [(1,p 0x1b6cd524daa51cc4cf1c831a3082),(1,p 0x1b6cd524baa51cc4cf1c831a3082),(2,p 0x1b6cc524aa649cc3cd1483122082),(2,p 0x1b54a5249a239cc34910830e1882),(2,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

end Pure14L118
