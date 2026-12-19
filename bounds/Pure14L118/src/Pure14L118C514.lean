import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32932 : Forces 14 118 11 [1,3,9,0,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step32933 : Forces 14 118 11 [1,3,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step62670 : Forces 14 118 12 [1,3,9,0,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step62671 : Forces 14 118 12 [1,3,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db29492a4a0e4473143188)] ?_
  decide +kernel

theorem step167041 : Forces 14 118 15 [1,3,9,0,10,11,8,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step177029 : Forces 14 118 16 [1,3,9,14,10,11,8,0,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step177030 : Forces 14 118 16 [1,3,9,14,10,11,8,15,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step177031 : Forces 14 118 16 [1,3,9,14,10,11,8,0,6,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177032 : Forces 14 118 16 [1,3,9,14,10,11,8,0,6,0,15,5,2] [] Required := by
  refine priced 3 [(1,p 0x15294926420e)] ?_
  decide +kernel

theorem step167042 : Forces 14 118 15 [1,3,9,14,10,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177030⟩, True.intro⟩, step177031⟩, step177032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177033 : Forces 14 118 16 [1,3,9,0,10,11,8,14,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step177034 : Forces 14 118 16 [1,3,9,15,10,11,8,14,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step177035 : Forces 14 118 16 [1,3,9,0,10,11,8,14,6,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177036 : Forces 14 118 16 [1,3,9,0,10,11,8,14,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167043 : Forces 14 118 15 [1,3,9,0,10,11,8,14,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177035⟩, step177036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177037 : Forces 14 118 16 [1,3,9,0,10,11,8,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step182843 : Forces 14 118 17 [1,3,9,15,10,11,8,0,6,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182844 : Forces 14 118 17 [1,3,9,15,10,11,8,16,6,14,0,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step182845 : Forces 14 118 17 [1,3,9,15,10,11,8,0,6,14,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step177038 : Forces 14 118 16 [1,3,9,15,10,11,8,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step182843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182844⟩, True.intro⟩, True.intro⟩, step182845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177039 : Forces 14 118 16 [1,3,9,0,10,11,8,15,6,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step177040 : Forces 14 118 16 [1,3,9,0,10,11,8,0,6,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167044 : Forces 14 118 15 [1,3,9,0,10,11,8,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step177037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177039⟩, True.intro⟩, True.intro⟩, step177040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167045 : Forces 14 118 15 [1,3,9,0,10,11,8,0,6,0,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step147943 : Forces 14 118 14 [1,3,9,0,10,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step167041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167043⟩, True.intro⟩, step167044⟩, step167045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108736 : Forces 14 118 13 [1,3,9,0,10,11,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step147943
  decide +kernel

theorem step62672 : Forces 14 118 12 [1,3,9,0,10,11,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step108736
  decide +kernel

theorem step62673 : Forces 14 118 12 [1,3,9,0,10,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step62674 : Forces 14 118 12 [1,3,9,0,10,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step62675 : Forces 14 118 12 [1,3,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32934 : Forces 14 118 11 [1,3,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62671⟩, True.intro⟩, step62672⟩, True.intro⟩, step62673⟩, True.intro⟩, step62674⟩, step62675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62676 : Forces 14 118 12 [1,3,9,0,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step62677 : Forces 14 118 12 [1,3,9,11,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step167046 : Forces 14 118 15 [1,3,9,0,11,10,8,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step177041 : Forces 14 118 16 [1,3,9,14,11,10,8,0,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step177042 : Forces 14 118 16 [1,3,9,14,11,10,8,15,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step177043 : Forces 14 118 16 [1,3,9,14,11,10,8,0,6,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177044 : Forces 14 118 16 [1,3,9,14,11,10,8,0,6,0,15,5,2] [] Required := by
  refine priced 3 [(1,p 0x15294926420e)] ?_
  decide +kernel

theorem step167047 : Forces 14 118 15 [1,3,9,14,11,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177042⟩, True.intro⟩, step177043⟩, step177044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177045 : Forces 14 118 16 [1,3,9,0,11,10,8,14,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step177046 : Forces 14 118 16 [1,3,9,15,11,10,8,14,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step177047 : Forces 14 118 16 [1,3,9,0,11,10,8,14,6,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177048 : Forces 14 118 16 [1,3,9,0,11,10,8,14,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167048 : Forces 14 118 15 [1,3,9,0,11,10,8,14,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step177045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177047⟩, step177048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177049 : Forces 14 118 16 [1,3,9,0,11,10,8,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step182846 : Forces 14 118 17 [1,3,9,15,11,10,8,0,6,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182847 : Forces 14 118 17 [1,3,9,15,11,10,8,16,6,14,0,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step182848 : Forces 14 118 17 [1,3,9,15,11,10,8,0,6,14,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step177050 : Forces 14 118 16 [1,3,9,15,11,10,8,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step182846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182847⟩, True.intro⟩, True.intro⟩, step182848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177051 : Forces 14 118 16 [1,3,9,0,11,10,8,15,6,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step177052 : Forces 14 118 16 [1,3,9,0,11,10,8,0,6,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167049 : Forces 14 118 15 [1,3,9,0,11,10,8,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step177049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177051⟩, True.intro⟩, True.intro⟩, step177052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167050 : Forces 14 118 15 [1,3,9,0,11,10,8,0,6,0,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step147944 : Forces 14 118 14 [1,3,9,0,11,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step167046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167048⟩, True.intro⟩, step167049⟩, step167050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108737 : Forces 14 118 13 [1,3,9,0,11,10,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step147944
  decide +kernel

theorem step62678 : Forces 14 118 12 [1,3,9,0,11,10,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step108737
  decide +kernel

theorem step62679 : Forces 14 118 12 [1,3,9,0,0,10,8,11,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step62680 : Forces 14 118 12 [1,3,9,0,0,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step62681 : Forces 14 118 12 [1,3,9,0,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32935 : Forces 14 118 11 [1,3,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62677⟩, step62678⟩, True.intro⟩, True.intro⟩, step62679⟩, True.intro⟩, step62680⟩, step62681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32936 : Forces 14 118 11 [1,3,9,0,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b5ca52479a58841842082102),(1,p 0x1954a5247962108),(1,p 0x1754a5247962108),(1,p 0x5ca5286962108)] ?_
  decide +kernel

theorem step32937 : Forces 14 118 11 [1,3,9,0,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884206962108)] ?_
  decide +kernel

theorem step32938 : Forces 14 118 11 [1,3,9,0,0,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e52924c941c79a58841842082102),(357,p 0x2e52924c841c79a2108),(357,p 0x2a52924c841c7962108),(1786,p 0xa94a4884207962108),(357,p 0x14a5084206962108)] ?_
  decide +kernel

theorem step17561 : Forces 14 118 10 [1,3,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32933⟩, step32934⟩, step32935⟩, True.intro⟩, step32936⟩, True.intro⟩, step32937⟩, step32938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32939 : Forces 14 118 11 [1,3,0,9,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32940 : Forces 14 118 11 [1,3,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step62682 : Forces 14 118 12 [1,3,0,9,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62683 : Forces 14 118 12 [1,3,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6db29492a4a0e4473143188)] ?_
  decide +kernel

theorem step62684 : Forces 14 118 12 [1,3,0,9,10,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step62685 : Forces 14 118 12 [1,3,0,9,10,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step62686 : Forces 14 118 12 [1,3,0,9,10,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108738 : Forces 14 118 13 [1,3,0,9,10,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108739 : Forces 14 118 13 [1,3,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147945 : Forces 14 118 14 [1,3,0,9,10,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147946 : Forces 14 118 14 [1,3,13,9,10,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147947 : Forces 14 118 14 [1,3,0,9,10,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step147948 : Forces 14 118 14 [1,3,0,9,10,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step108740 : Forces 14 118 13 [1,3,0,9,10,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147947⟩, True.intro⟩, step147948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108741 : Forces 14 118 13 [1,3,0,9,10,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108742 : Forces 14 118 13 [1,3,0,9,10,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62687 : Forces 14 118 12 [1,3,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108739⟩, True.intro⟩, True.intro⟩, step108740⟩, True.intro⟩, step108741⟩, True.intro⟩, step108742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32941 : Forces 14 118 11 [1,3,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62683⟩, True.intro⟩, True.intro⟩, step62684⟩, True.intro⟩, step62685⟩, True.intro⟩, step62686⟩, step62687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62688 : Forces 14 118 12 [1,3,0,9,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step62689 : Forces 14 118 12 [1,3,11,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a49321071a2948)] ?_
  decide +kernel

theorem step108743 : Forces 14 118 13 [1,3,0,9,11,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108744 : Forces 14 118 13 [1,3,12,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step108745 : Forces 14 118 13 [1,3,0,9,11,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108746 : Forces 14 118 13 [1,3,0,9,11,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step147949 : Forces 14 118 14 [1,3,0,9,11,10,8,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147950 : Forces 14 118 14 [1,3,13,9,11,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147951 : Forces 14 118 14 [1,3,0,9,11,10,8,13,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step147952 : Forces 14 118 14 [1,3,0,9,11,10,8,0,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108747 : Forces 14 118 13 [1,3,0,9,11,10,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147951⟩, True.intro⟩, step147952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62690 : Forces 14 118 12 [1,3,0,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108745⟩, True.intro⟩, step108746⟩, step108747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108748 : Forces 14 118 13 [1,3,0,9,0,10,8,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108749 : Forces 14 118 13 [1,3,12,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step147953 : Forces 14 118 14 [1,3,0,9,12,10,8,11,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147954 : Forces 14 118 14 [1,3,13,9,12,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147955 : Forces 14 118 14 [1,3,0,9,12,10,8,11,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step147956 : Forces 14 118 14 [1,3,0,9,12,10,8,11,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108750 : Forces 14 118 13 [1,3,0,9,12,10,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147955⟩, step147956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108751 : Forces 14 118 13 [1,3,0,9,0,10,8,11,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108752 : Forces 14 118 13 [1,3,0,9,0,10,8,11,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62691 : Forces 14 118 12 [1,3,0,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108749⟩, True.intro⟩, step108750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108751⟩, step108752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108753 : Forces 14 118 13 [1,3,0,9,0,10,8,0,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step147957 : Forces 14 118 14 [1,3,12,9,0,10,8,0,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step147958 : Forces 14 118 14 [1,3,12,9,13,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147959 : Forces 14 118 14 [1,3,12,9,0,10,8,13,6,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step147960 : Forces 14 118 14 [1,3,12,9,0,10,8,0,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108754 : Forces 14 118 13 [1,3,12,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147958⟩, True.intro⟩, True.intro⟩, step147959⟩, True.intro⟩, True.intro⟩, step147960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108755 : Forces 14 118 13 [1,3,0,9,12,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108756 : Forces 14 118 13 [1,3,0,9,0,10,8,12,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108757 : Forces 14 118 13 [1,3,0,9,0,10,8,0,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62692 : Forces 14 118 12 [1,3,0,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108754⟩, True.intro⟩, step108755⟩, True.intro⟩, True.intro⟩, step108756⟩, True.intro⟩, True.intro⟩, step108757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62693 : Forces 14 118 12 [1,3,0,9,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32942 : Forces 14 118 11 [1,3,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62689⟩, True.intro⟩, step62690⟩, True.intro⟩, True.intro⟩, step62691⟩, True.intro⟩, step62692⟩, step62693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62694 : Forces 14 118 12 [1,3,0,9,0,0,8,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step62695 : Forces 14 118 12 [1,3,11,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step108758 : Forces 14 118 13 [1,3,0,9,11,0,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108759 : Forces 14 118 13 [1,3,12,9,11,0,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108760 : Forces 14 118 13 [1,3,0,9,11,12,8,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108761 : Forces 14 118 13 [1,3,0,9,11,0,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step147961 : Forces 14 118 14 [1,3,0,9,11,0,8,10,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step147962 : Forces 14 118 14 [1,3,13,9,11,0,8,10,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147963 : Forces 14 118 14 [1,3,0,9,11,13,8,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step147964 : Forces 14 118 14 [1,3,0,9,11,0,8,10,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108762 : Forces 14 118 13 [1,3,0,9,11,0,8,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147962⟩, True.intro⟩, True.intro⟩, step147963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62696 : Forces 14 118 12 [1,3,0,9,11,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108759⟩, True.intro⟩, True.intro⟩, step108760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108761⟩, step108762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108763 : Forces 14 118 13 [1,3,0,9,0,11,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108764 : Forces 14 118 13 [1,3,12,9,0,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147965 : Forces 14 118 14 [1,3,0,9,12,11,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147966 : Forces 14 118 14 [1,3,13,9,12,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147967 : Forces 14 118 14 [1,3,0,9,12,11,8,10,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step147968 : Forces 14 118 14 [1,3,0,9,12,11,8,10,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step108765 : Forces 14 118 13 [1,3,0,9,12,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147967⟩, step147968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108766 : Forces 14 118 13 [1,3,0,9,0,11,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108767 : Forces 14 118 13 [1,3,0,9,0,11,8,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62697 : Forces 14 118 12 [1,3,0,9,0,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108764⟩, True.intro⟩, step108765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108766⟩, step108767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108768 : Forces 14 118 13 [1,3,0,9,0,0,8,10,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step108769 : Forces 14 118 13 [1,3,12,9,0,0,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108770 : Forces 14 118 13 [1,3,0,9,12,0,8,10,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step147969 : Forces 14 118 14 [1,3,0,9,0,12,8,10,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147970 : Forces 14 118 14 [1,3,13,9,0,12,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147971 : Forces 14 118 14 [1,3,0,9,13,12,8,10,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step147972 : Forces 14 118 14 [1,3,0,9,0,12,8,10,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108771 : Forces 14 118 13 [1,3,0,9,0,12,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147970⟩, True.intro⟩, step147971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108772 : Forces 14 118 13 [1,3,0,9,0,0,8,10,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62698 : Forces 14 118 12 [1,3,0,9,0,0,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108769⟩, True.intro⟩, step108770⟩, step108771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62699 : Forces 14 118 12 [1,3,0,9,0,0,8,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32943 : Forces 14 118 11 [1,3,0,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62695⟩, True.intro⟩, step62696⟩, step62697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62698⟩, step62699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62700 : Forces 14 118 12 [1,3,0,9,0,0,8,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62701 : Forces 14 118 12 [1,3,11,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692a520e4cf1ca40a51852882942),(167,p 0x366ad42d692a520e4cf1ca40a51852882942),(333,p 0x365ad454941c89a2948)] ?_
  decide +kernel

theorem step62702 : Forces 14 118 12 [1,3,0,9,11,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108773 : Forces 14 118 13 [1,3,0,9,0,11,8,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108774 : Forces 14 118 13 [1,3,12,9,0,11,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108775 : Forces 14 118 13 [1,3,0,9,12,11,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step147973 : Forces 14 118 14 [1,3,0,9,0,11,8,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147974 : Forces 14 118 14 [1,3,13,9,0,11,8,12,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147975 : Forces 14 118 14 [1,3,0,9,13,11,8,12,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step147976 : Forces 14 118 14 [1,3,0,9,0,11,8,12,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108776 : Forces 14 118 13 [1,3,0,9,0,11,8,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147974⟩, True.intro⟩, step147975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108777 : Forces 14 118 13 [1,3,0,9,0,11,8,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62703 : Forces 14 118 12 [1,3,0,9,0,11,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108774⟩, True.intro⟩, step108775⟩, True.intro⟩, True.intro⟩, step108776⟩, True.intro⟩, True.intro⟩, step108777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108778 : Forces 14 118 13 [1,3,0,9,0,0,8,11,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step108779 : Forces 14 118 13 [1,3,12,9,0,0,8,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108780 : Forces 14 118 13 [1,3,0,9,12,0,8,11,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step147977 : Forces 14 118 14 [1,3,0,9,0,12,8,11,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147978 : Forces 14 118 14 [1,3,13,9,0,12,8,11,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147979 : Forces 14 118 14 [1,3,0,9,13,12,8,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step147980 : Forces 14 118 14 [1,3,0,9,0,12,8,11,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108781 : Forces 14 118 13 [1,3,0,9,0,12,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147978⟩, True.intro⟩, step147979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108782 : Forces 14 118 13 [1,3,0,9,0,0,8,11,6,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62704 : Forces 14 118 12 [1,3,0,9,0,0,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108779⟩, True.intro⟩, step108780⟩, step108781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62705 : Forces 14 118 12 [1,3,0,9,0,0,8,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32944 : Forces 14 118 11 [1,3,0,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62701⟩, True.intro⟩, step62702⟩, step62703⟩, True.intro⟩, step62704⟩, True.intro⟩, True.intro⟩, step62705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62706 : Forces 14 118 12 [1,3,0,9,0,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62707 : Forces 14 118 12 [1,3,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step108783 : Forces 14 118 13 [1,3,0,9,11,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108784 : Forces 14 118 13 [1,3,12,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step108785 : Forces 14 118 13 [1,3,0,9,11,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108786 : Forces 14 118 13 [1,3,0,9,11,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step108787 : Forces 14 118 13 [1,3,0,9,11,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x2e520e4c831439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step62708 : Forces 14 118 12 [1,3,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108784⟩, True.intro⟩, True.intro⟩, step108785⟩, True.intro⟩, step108786⟩, True.intro⟩, step108787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108788 : Forces 14 118 13 [1,3,0,9,0,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108789 : Forces 14 118 13 [1,3,12,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step147981 : Forces 14 118 14 [1,3,0,9,12,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147982 : Forces 14 118 14 [1,3,13,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step147983 : Forces 14 118 14 [1,3,0,9,12,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147984 : Forces 14 118 14 [1,3,0,9,12,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108790 : Forces 14 118 13 [1,3,0,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147983⟩, True.intro⟩, step147984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147985 : Forces 14 118 14 [1,3,0,9,0,11,8,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147986 : Forces 14 118 14 [1,3,13,9,0,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step167051 : Forces 14 118 15 [1,3,0,9,13,11,8,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167052 : Forces 14 118 15 [1,3,14,9,13,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step167053 : Forces 14 118 15 [1,3,0,9,13,11,8,12,6,14,10,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step147987 : Forces 14 118 14 [1,3,0,9,13,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step167051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147988 : Forces 14 118 14 [1,3,0,9,0,11,8,12,6,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step108791 : Forces 14 118 13 [1,3,0,9,0,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step147985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147986⟩, True.intro⟩, step147987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108792 : Forces 14 118 13 [1,3,0,9,0,11,8,0,6,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62709 : Forces 14 118 12 [1,3,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step108788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108789⟩, True.intro⟩, step108790⟩, True.intro⟩, True.intro⟩, step108791⟩, True.intro⟩, step108792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62710 : Forces 14 118 12 [1,3,0,9,0,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step62711 : Forces 14 118 12 [1,3,0,9,0,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step32945 : Forces 14 118 11 [1,3,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step62706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62707⟩, True.intro⟩, step62708⟩, step62709⟩, True.intro⟩, step62710⟩, True.intro⟩, step62711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17562 : Forces 14 118 10 [1,3,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32940⟩, True.intro⟩, step32941⟩, step32942⟩, True.intro⟩, step32943⟩, True.intro⟩, step32944⟩, step32945⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
