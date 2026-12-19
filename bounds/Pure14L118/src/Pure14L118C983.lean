import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22286 : Forces 14 118 10 [3,1,0,0,0,7,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22287 : Forces 14 118 10 [3,1,9,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(233,p 0xdb66a925d524e62278c41862083102),(465,p 0xdb6629255324e61e68a41852082102),(697,p 0x6d529492688e730d24420c2104),(349,p 0xdaa52924cf1ce61a2108),(814,p 0xbaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step41750 : Forces 14 118 11 [3,1,0,9,0,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step41751 : Forces 14 118 11 [3,1,10,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492aa92730f18a40c51852882942),(834,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step41752 : Forces 14 118 11 [3,1,0,9,10,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step79892 : Forces 14 118 12 [3,1,0,9,0,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79893 : Forces 14 118 12 [3,1,11,9,0,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a2948),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step79894 : Forces 14 118 12 [3,1,0,9,11,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b948389418420a34618830c2),(2,p 0x1b6cd524b948389418420a34518828c2),(1,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step79895 : Forces 14 118 12 [3,1,0,9,0,7,10,11,5,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d520528e294626414834618830c2),(334,p 0xdb25a9229481e314824418820c2),(666,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step79896 : Forces 14 118 12 [3,1,0,9,0,7,10,0,5,11,0,6,2] [] Required := by
  refine priced 9998 [(694,p 0x366ad435692e520e250622394834518828c2),(278,p 0x366ad435692a520e25061e31482c518820c2),(139,p 0x1b2d6a2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step79897 : Forces 14 118 12 [3,1,0,9,0,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step41753 : Forces 14 118 11 [3,1,0,9,0,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79893⟩, True.intro⟩, step79894⟩, True.intro⟩, True.intro⟩, step79895⟩, True.intro⟩, step79896⟩, step79897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79898 : Forces 14 118 12 [3,1,0,9,0,7,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step79899 : Forces 14 118 12 [3,1,11,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step79900 : Forces 14 118 12 [3,1,0,9,11,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x36d9aa48b520a92730839439c834618830c2),(312,p 0x36d9aa48b520a92730839439c834518828c2),(313,p 0x36d9aa48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step79901 : Forces 14 118 12 [3,1,0,9,0,7,11,10,5,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d520528e294626414834618830c2),(334,p 0xdb25a9229481e314824418820c2),(666,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step79902 : Forces 14 118 12 [3,1,0,9,0,7,0,10,5,11,0,6,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step127968 : Forces 14 118 13 [3,1,0,9,0,7,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127969 : Forces 14 118 13 [3,1,12,9,0,7,0,10,5,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce61a2948)] ?_
  decide +kernel

theorem step127970 : Forces 14 118 13 [3,1,0,9,12,7,0,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step127971 : Forces 14 118 13 [3,1,0,9,0,7,12,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step127972 : Forces 14 118 13 [3,1,0,9,0,7,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step79903 : Forces 14 118 12 [3,1,0,9,0,7,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step127968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127969⟩, True.intro⟩, step127970⟩, True.intro⟩, step127971⟩, True.intro⟩, True.intro⟩, step127972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41754 : Forces 14 118 11 [3,1,0,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79899⟩, True.intro⟩, step79900⟩, True.intro⟩, step79901⟩, True.intro⟩, True.intro⟩, step79902⟩, step79903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41755 : Forces 14 118 11 [3,1,0,9,0,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step79904 : Forces 14 118 12 [3,1,0,9,0,7,0,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79905 : Forces 14 118 12 [3,1,11,9,0,7,0,0,5,0,10,6,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94a493447398314a),(1428,p 0xb94a4933c7398314a),(1429,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step79906 : Forces 14 118 12 [3,1,0,9,11,7,0,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step79907 : Forces 14 118 12 [3,1,0,9,0,7,11,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79908 : Forces 14 118 12 [3,1,0,9,0,7,0,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79909 : Forces 14 118 12 [3,1,0,9,0,7,0,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step41756 : Forces 14 118 11 [3,1,0,9,0,7,0,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step79904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79905⟩, True.intro⟩, step79906⟩, True.intro⟩, step79907⟩, step79908⟩, True.intro⟩, step79909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22288 : Forces 14 118 10 [3,1,0,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41751⟩, True.intro⟩, step41752⟩, True.intro⟩, step41753⟩, step41754⟩, True.intro⟩, step41755⟩, step41756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22289 : Forces 14 118 10 [3,1,0,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xdb66a9265528e612728f34618830c2),(2,p 0xdb66a925d524e612728f34618828c2),(1,p 0xdae52924d11ce60e728b1c318818c2),(1,p 0x6d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step41757 : Forces 14 118 11 [3,1,0,0,0,7,9,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step41758 : Forces 14 118 11 [3,1,10,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step79910 : Forces 14 118 12 [3,1,0,10,0,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79911 : Forces 14 118 12 [3,1,11,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step79912 : Forces 14 118 12 [3,1,0,10,11,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step79913 : Forces 14 118 12 [3,1,0,10,0,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step79914 : Forces 14 118 12 [3,1,0,10,0,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127973 : Forces 14 118 13 [3,1,0,10,0,7,9,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127974 : Forces 14 118 13 [3,1,12,10,0,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step127975 : Forces 14 118 13 [3,1,0,10,12,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step127976 : Forces 14 118 13 [3,1,0,10,0,7,9,12,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step127977 : Forces 14 118 13 [3,1,0,10,0,7,9,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step79915 : Forces 14 118 12 [3,1,0,10,0,7,9,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step127973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127974⟩, True.intro⟩, step127975⟩, True.intro⟩, True.intro⟩, step127976⟩, True.intro⟩, step127977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41759 : Forces 14 118 11 [3,1,0,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79911⟩, True.intro⟩, step79912⟩, True.intro⟩, True.intro⟩, step79913⟩, True.intro⟩, step79914⟩, step79915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41760 : Forces 14 118 11 [3,1,0,0,10,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(625,p 0x6db35492e520e250612828f34618828c2),(208,p 0x6db35492e520e250612828f2c518828c2),(417,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step41761 : Forces 14 118 11 [3,1,0,0,0,7,9,10,5,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x6db35491aa40b51c528c4d334618830c2),(196,p 0x36d98a48a520528e44d24418820c2),(490,p 0x1b6ca52452903cd24418820c2),(294,p 0x1b5ca52452903cd24418820c2),(589,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step41762 : Forces 14 118 11 [3,1,0,0,0,7,9,0,5,10,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step41763 : Forces 14 118 11 [3,1,0,0,0,7,9,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step22290 : Forces 14 118 10 [3,1,0,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41758⟩, step41759⟩, step41760⟩, True.intro⟩, True.intro⟩, step41761⟩, True.intro⟩, step41762⟩, step41763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41764 : Forces 14 118 11 [3,1,0,0,0,7,0,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41765 : Forces 14 118 11 [3,1,10,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step79916 : Forces 14 118 12 [3,1,0,10,0,7,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step79917 : Forces 14 118 12 [3,1,11,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step79918 : Forces 14 118 12 [3,1,0,10,11,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939449c834618830c2),(416,p 0x36d9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step79919 : Forces 14 118 12 [3,1,0,10,0,7,11,9,5,0,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d520528e294626414834618830c2),(334,p 0xdb25a9229481e314824418820c2),(666,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step79920 : Forces 14 118 12 [3,1,0,10,0,7,0,9,5,11,0,6,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step127978 : Forces 14 118 13 [3,1,0,10,0,7,0,9,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127979 : Forces 14 118 13 [3,1,12,10,0,7,0,9,5,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step127980 : Forces 14 118 13 [3,1,0,10,12,7,0,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step127981 : Forces 14 118 13 [3,1,0,10,0,7,12,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step127982 : Forces 14 118 13 [3,1,0,10,0,7,0,9,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step79921 : Forces 14 118 12 [3,1,0,10,0,7,0,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step127978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127979⟩, True.intro⟩, step127980⟩, True.intro⟩, step127981⟩, True.intro⟩, True.intro⟩, step127982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41766 : Forces 14 118 11 [3,1,0,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79917⟩, True.intro⟩, step79918⟩, True.intro⟩, step79919⟩, True.intro⟩, True.intro⟩, step79920⟩, step79921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41767 : Forces 14 118 11 [3,1,0,0,10,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x6db35491aa41524e612728f34618830c2),(370,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step41768 : Forces 14 118 11 [3,1,0,0,0,7,10,9,5,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x6db35491aa40b51c528c4d334618830c2),(196,p 0x36d98a48a520528e44d24418820c2),(490,p 0x1b6ca52452903cd24418820c2),(294,p 0x1b5ca52452903cd24418820c2),(589,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step41769 : Forces 14 118 11 [3,1,0,0,0,7,0,9,5,10,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step79922 : Forces 14 118 12 [3,1,0,0,0,7,0,9,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step79923 : Forces 14 118 12 [3,1,11,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine priced 10000 [(588,p 0x1b2d4914a41320e61a58841842082102),(2353,p 0x14a5111ce61a2108),(3530,p 0x294a162108)] ?_
  decide +kernel

theorem step127983 : Forces 14 118 13 [3,1,0,11,0,7,0,9,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127984 : Forces 14 118 13 [3,1,12,11,0,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127985 : Forces 14 118 13 [3,1,0,11,12,7,0,9,5,0,10,6,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step158282 : Forces 14 118 14 [3,1,0,11,0,7,12,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158283 : Forces 14 118 14 [3,1,13,11,0,7,12,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step158284 : Forces 14 118 14 [3,1,0,11,13,7,12,9,5,0,10,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa40a51c528c34618830c2),(666,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step158285 : Forces 14 118 14 [3,1,0,11,0,7,12,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step127986 : Forces 14 118 13 [3,1,0,11,0,7,12,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step158282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158283⟩, True.intro⟩, step158284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127987 : Forces 14 118 13 [3,1,0,11,0,7,0,9,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79924 : Forces 14 118 12 [3,1,0,11,0,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step127983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127984⟩, True.intro⟩, step127985⟩, True.intro⟩, step127986⟩, True.intro⟩, True.intro⟩, step127987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79925 : Forces 14 118 12 [3,1,0,0,11,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step79926 : Forces 14 118 12 [3,1,0,0,0,7,11,9,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79927 : Forces 14 118 12 [3,1,0,0,0,7,0,9,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step41770 : Forces 14 118 11 [3,1,0,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step79922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79923⟩, step79924⟩, step79925⟩, True.intro⟩, step79926⟩, True.intro⟩, True.intro⟩, step79927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22291 : Forces 14 118 10 [3,1,0,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41765⟩, step41766⟩, step41767⟩, True.intro⟩, step41768⟩, True.intro⟩, True.intro⟩, step41769⟩, step41770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22292 : Forces 14 118 10 [3,1,0,0,0,7,0,0,5,9,0,6,2] [] Required := by
  refine priced 10002 [(662,p 0xd9ab50d5a4baa51cc44f34618828c2),(73,p 0xd9ab50d5a4aa649cc3cd24418820c2),(147,p 0xd9ab50d5a4aa641cc3cd24418820c2),(74,p 0xd9ab50b5a4aa641cc3cd24418820c2),(294,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41771 : Forces 14 118 11 [3,1,0,0,0,7,0,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41772 : Forces 14 118 11 [3,1,10,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x366a9255324e61e68a41852082902),(1,p 0x52944d11ce61a2108)] ?_
  decide +kernel

theorem step79928 : Forces 14 118 12 [3,1,0,10,0,7,0,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79929 : Forces 14 118 12 [3,1,11,10,0,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79930 : Forces 14 118 12 [3,1,0,10,11,7,0,0,5,0,9,6,2] [] Required := by
  refine priced 10003 [(323,p 0x1b354932a92730939441c834618830c2),(322,p 0x1b35492e992730839439c834618828c2),(323,p 0x1b35492a992730839439c82c518820c2),(322,p 0x2239ce)] ?_
  decide +kernel

theorem step127988 : Forces 14 118 13 [3,1,0,10,0,7,11,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127989 : Forces 14 118 13 [3,1,12,10,0,7,11,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72902946),(1539,p 0x2a52924c841c314a),(1538,p 0x294a)] ?_
  decide +kernel

theorem step127990 : Forces 14 118 13 [3,1,0,10,12,7,11,0,5,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524b9483894184a0a34618828c2)] ?_
  decide +kernel

theorem step127991 : Forces 14 118 13 [3,1,0,10,0,7,11,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step127992 : Forces 14 118 13 [3,1,0,10,0,7,11,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step79931 : Forces 14 118 12 [3,1,0,10,0,7,11,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step127988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127989⟩, True.intro⟩, step127990⟩, True.intro⟩, True.intro⟩, step127991⟩, True.intro⟩, step127992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127993 : Forces 14 118 13 [3,1,0,10,0,7,0,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127994 : Forces 14 118 13 [3,1,12,10,0,7,0,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step127995 : Forces 14 118 13 [3,1,0,10,12,7,0,11,5,0,9,6,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step158286 : Forces 14 118 14 [3,1,0,10,0,7,12,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158287 : Forces 14 118 14 [3,1,13,10,0,7,12,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158288 : Forces 14 118 14 [3,1,0,10,13,7,12,11,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step158289 : Forces 14 118 14 [3,1,0,10,0,7,12,11,5,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step127996 : Forces 14 118 13 [3,1,0,10,0,7,12,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step158286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158287⟩, True.intro⟩, step158288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127997 : Forces 14 118 13 [3,1,0,10,0,7,0,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step79932 : Forces 14 118 12 [3,1,0,10,0,7,0,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step127993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127994⟩, True.intro⟩, step127995⟩, True.intro⟩, step127996⟩, True.intro⟩, True.intro⟩, step127997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79933 : Forces 14 118 12 [3,1,0,10,0,7,0,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step41773 : Forces 14 118 11 [3,1,0,10,0,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step79928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79929⟩, True.intro⟩, step79930⟩, True.intro⟩, step79931⟩, step79932⟩, True.intro⟩, step79933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41774 : Forces 14 118 11 [3,1,0,0,10,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step41775 : Forces 14 118 11 [3,1,0,0,0,7,10,0,5,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step41776 : Forces 14 118 11 [3,1,0,0,0,7,0,10,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step41777 : Forces 14 118 11 [3,1,0,0,0,7,0,0,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step22293 : Forces 14 118 10 [3,1,0,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step41771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41772⟩, step41773⟩, step41774⟩, True.intro⟩, step41775⟩, step41776⟩, True.intro⟩, step41777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12073 : Forces 14 118 9 [3,1,0,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step22286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22287⟩, step22288⟩, step22289⟩, True.intro⟩, step22290⟩, step22291⟩, True.intro⟩, step22292⟩, step22293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5204 : Forces 14 118 8 [3,1,0,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12073
  decide +kernel

end Pure14L118
