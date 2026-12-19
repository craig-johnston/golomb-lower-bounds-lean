import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32953 : Forces 14 118 11 [1,3,0,0,0,9,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step62748 : Forces 14 118 12 [1,3,10,0,0,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step108873 : Forces 14 118 13 [1,3,10,11,0,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step108874 : Forces 14 118 13 [1,3,10,11,12,9,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step108875 : Forces 14 118 13 [1,3,10,11,0,9,8,12,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6d529491a2948),(1,p 0x1754a524294a)] ?_
  decide +kernel

theorem step177070 : Forces 14 118 16 [1,3,10,11,0,9,8,0,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step177071 : Forces 14 118 16 [1,3,10,11,15,9,8,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step177072 : Forces 14 118 16 [1,3,10,11,0,9,8,15,6,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step177073 : Forces 14 118 16 [1,3,10,11,0,9,8,0,6,12,15,5,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step167062 : Forces 14 118 15 [1,3,10,11,0,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step177070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177071⟩, True.intro⟩, True.intro⟩, step177072⟩, True.intro⟩, True.intro⟩, step177073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148025 : Forces 14 118 14 [1,3,10,11,0,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167062
  decide +kernel

theorem step108876 : Forces 14 118 13 [1,3,10,11,0,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148025
  decide +kernel

theorem step108877 : Forces 14 118 13 [1,3,10,11,0,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62749 : Forces 14 118 12 [1,3,10,11,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108874⟩, True.intro⟩, True.intro⟩, step108875⟩, True.intro⟩, step108876⟩, step108877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108878 : Forces 14 118 13 [1,3,10,0,11,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108879 : Forces 14 118 13 [1,3,10,12,11,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b9483894184a0a),(189,p 0x1b6cd524b948389418420a),(189,p 0xdb66a9254941c4a0c),(188,p 0xdb6629254941c4a0c),(189,p 0x6d52949264a0e),(189,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108880 : Forces 14 118 13 [1,3,10,0,11,9,8,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step177074 : Forces 14 118 16 [1,3,10,0,11,9,8,0,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177075 : Forces 14 118 16 [1,3,10,15,11,9,8,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182856 : Forces 14 118 17 [1,3,10,0,11,9,8,15,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182857 : Forces 14 118 17 [1,3,10,16,11,9,8,15,6,12,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step182858 : Forces 14 118 17 [1,3,10,0,11,9,8,15,6,12,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177076 : Forces 14 118 16 [1,3,10,0,11,9,8,15,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177077 : Forces 14 118 16 [1,3,10,0,11,9,8,0,6,12,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step167063 : Forces 14 118 15 [1,3,10,0,11,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step177074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177076⟩, True.intro⟩, True.intro⟩, step177077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148026 : Forces 14 118 14 [1,3,10,0,11,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167063
  decide +kernel

theorem step108881 : Forces 14 118 13 [1,3,10,0,11,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148026
  decide +kernel

theorem step108882 : Forces 14 118 13 [1,3,10,0,11,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62750 : Forces 14 118 12 [1,3,10,0,11,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108880⟩, True.intro⟩, step108881⟩, step108882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62751 : Forces 14 118 12 [1,3,10,0,0,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62752 : Forces 14 118 12 [1,3,10,0,0,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step62753 : Forces 14 118 12 [1,3,10,0,0,9,8,0,6,0,11,5,2] [] Required := by
  refine priced 10 [(1,p 0xa94a49321071a58841842082102),(1,p 0xa94a49321071a2108),(1,p 0x2a529221081a2108),(1,p 0x2a52922108162108),(2,p 0x52942108162108)] ?_
  decide +kernel

theorem step32954 : Forces 14 118 11 [1,3,10,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62749⟩, step62750⟩, True.intro⟩, True.intro⟩, step62751⟩, True.intro⟩, step62752⟩, step62753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62754 : Forces 14 118 12 [1,3,0,10,0,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108883 : Forces 14 118 13 [1,3,11,10,0,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step108884 : Forces 14 118 13 [1,3,11,10,12,9,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step108885 : Forces 14 118 13 [1,3,11,10,0,9,8,12,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6d529491a2948),(1,p 0x1754a524294a)] ?_
  decide +kernel

theorem step148027 : Forces 14 118 14 [1,3,11,10,0,9,8,0,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148028 : Forces 14 118 14 [1,3,11,10,13,9,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148029 : Forces 14 118 14 [1,3,11,10,0,9,8,13,6,12,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step148030 : Forces 14 118 14 [1,3,11,10,0,9,8,0,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108886 : Forces 14 118 13 [1,3,11,10,0,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148028⟩, True.intro⟩, True.intro⟩, step148029⟩, True.intro⟩, True.intro⟩, step148030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108887 : Forces 14 118 13 [1,3,11,10,0,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62755 : Forces 14 118 12 [1,3,11,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108884⟩, True.intro⟩, True.intro⟩, step108885⟩, True.intro⟩, step108886⟩, step108887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108888 : Forces 14 118 13 [1,3,0,10,11,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108889 : Forces 14 118 13 [1,3,12,10,11,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cd524b948389418420a),(422,p 0x1b6cc524a948389418420a),(94,p 0xdb65a924c941c420c),(235,p 0xdb252924c941c420c),(141,p 0xdae52924c841c420c),(47,p 0x1b294a26420e),(93,p 0x6ca5284210),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step108890 : Forces 14 118 13 [1,3,0,10,11,9,8,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step108891 : Forces 14 118 13 [1,3,0,10,11,9,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108892 : Forces 14 118 13 [1,3,0,10,11,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62756 : Forces 14 118 12 [1,3,0,10,11,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108890⟩, True.intro⟩, step108891⟩, step108892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62757 : Forces 14 118 12 [1,3,0,10,0,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62758 : Forces 14 118 12 [1,3,0,10,0,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step108893 : Forces 14 118 13 [1,3,0,10,0,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108894 : Forces 14 118 13 [1,3,12,10,0,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148031 : Forces 14 118 14 [1,3,0,10,12,9,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148032 : Forces 14 118 14 [1,3,13,10,12,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148033 : Forces 14 118 14 [1,3,0,10,12,9,8,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148034 : Forces 14 118 14 [1,3,0,10,12,9,8,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step108895 : Forces 14 118 13 [1,3,0,10,12,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148033⟩, True.intro⟩, step148034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108896 : Forces 14 118 13 [1,3,0,10,0,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108897 : Forces 14 118 13 [1,3,0,10,0,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62759 : Forces 14 118 12 [1,3,0,10,0,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108894⟩, True.intro⟩, step108895⟩, True.intro⟩, True.intro⟩, step108896⟩, True.intro⟩, step108897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32955 : Forces 14 118 11 [1,3,0,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62755⟩, True.intro⟩, step62756⟩, True.intro⟩, True.intro⟩, step62757⟩, True.intro⟩, step62758⟩, step62759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62760 : Forces 14 118 12 [1,3,0,0,10,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step108898 : Forces 14 118 13 [1,3,11,0,10,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108899 : Forces 14 118 13 [1,3,11,12,10,9,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148035 : Forces 14 118 14 [1,3,11,0,10,9,8,12,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step148036 : Forces 14 118 14 [1,3,11,13,10,9,8,12,6,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step148037 : Forces 14 118 14 [1,3,11,0,10,9,8,12,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148038 : Forces 14 118 14 [1,3,11,0,10,9,8,12,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108900 : Forces 14 118 13 [1,3,11,0,10,9,8,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148037⟩, step148038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148039 : Forces 14 118 14 [1,3,11,0,10,9,8,0,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148040 : Forces 14 118 14 [1,3,11,13,10,9,8,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step148041 : Forces 14 118 14 [1,3,11,0,10,9,8,13,6,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step148042 : Forces 14 118 14 [1,3,11,0,10,9,8,0,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108901 : Forces 14 118 13 [1,3,11,0,10,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148041⟩, True.intro⟩, True.intro⟩, step148042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108902 : Forces 14 118 13 [1,3,11,0,10,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62761 : Forces 14 118 12 [1,3,11,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108900⟩, True.intro⟩, step108901⟩, step108902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108903 : Forces 14 118 13 [1,3,0,11,10,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108904 : Forces 14 118 13 [1,3,12,11,10,9,8,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148043 : Forces 14 118 14 [1,3,0,11,10,9,8,12,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148044 : Forces 14 118 14 [1,3,13,11,10,9,8,12,6,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step148045 : Forces 14 118 14 [1,3,0,11,10,9,8,12,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148046 : Forces 14 118 14 [1,3,0,11,10,9,8,12,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108905 : Forces 14 118 13 [1,3,0,11,10,9,8,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148045⟩, step148046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108906 : Forces 14 118 13 [1,3,0,11,10,9,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108907 : Forces 14 118 13 [1,3,0,11,10,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62762 : Forces 14 118 12 [1,3,0,11,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108905⟩, True.intro⟩, step108906⟩, step108907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62763 : Forces 14 118 12 [1,3,0,0,10,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62764 : Forces 14 118 12 [1,3,0,0,10,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step108908 : Forces 14 118 13 [1,3,0,0,10,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108909 : Forces 14 118 13 [1,3,12,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148047 : Forces 14 118 14 [1,3,0,12,10,9,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148048 : Forces 14 118 14 [1,3,13,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148049 : Forces 14 118 14 [1,3,0,12,10,9,8,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step148050 : Forces 14 118 14 [1,3,0,12,10,9,8,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step108910 : Forces 14 118 13 [1,3,0,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148049⟩, True.intro⟩, step148050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108911 : Forces 14 118 13 [1,3,0,0,10,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108912 : Forces 14 118 13 [1,3,0,0,10,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62765 : Forces 14 118 12 [1,3,0,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108909⟩, step108910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108911⟩, True.intro⟩, step108912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32956 : Forces 14 118 11 [1,3,0,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62761⟩, step62762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62763⟩, True.intro⟩, step62764⟩, step62765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62766 : Forces 14 118 12 [1,3,0,0,0,9,8,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step62767 : Forces 14 118 12 [1,3,11,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step108913 : Forces 14 118 13 [1,3,0,11,0,9,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108914 : Forces 14 118 13 [1,3,12,11,0,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step148051 : Forces 14 118 14 [1,3,0,11,12,9,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148052 : Forces 14 118 14 [1,3,13,11,12,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step148053 : Forces 14 118 14 [1,3,0,11,12,9,8,10,6,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148054 : Forces 14 118 14 [1,3,0,11,12,9,8,10,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step108915 : Forces 14 118 13 [1,3,0,11,12,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148053⟩, step148054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108916 : Forces 14 118 13 [1,3,0,11,0,9,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108917 : Forces 14 118 13 [1,3,0,11,0,9,8,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62768 : Forces 14 118 12 [1,3,0,11,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108914⟩, True.intro⟩, step108915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108916⟩, step108917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108918 : Forces 14 118 13 [1,3,0,0,11,9,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108919 : Forces 14 118 13 [1,3,12,0,11,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step148055 : Forces 14 118 14 [1,3,0,12,11,9,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148056 : Forces 14 118 14 [1,3,13,12,11,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step148057 : Forces 14 118 14 [1,3,0,12,11,9,8,10,6,13,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148058 : Forces 14 118 14 [1,3,0,12,11,9,8,10,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108920 : Forces 14 118 13 [1,3,0,12,11,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148057⟩, step148058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108921 : Forces 14 118 13 [1,3,0,0,11,9,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108922 : Forces 14 118 13 [1,3,0,0,11,9,8,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62769 : Forces 14 118 12 [1,3,0,0,11,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108919⟩, step108920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108921⟩, step108922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62770 : Forces 14 118 12 [1,3,0,0,0,9,8,10,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step62771 : Forces 14 118 12 [1,3,0,0,0,9,8,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32957 : Forces 14 118 11 [1,3,0,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62767⟩, step62768⟩, step62769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62770⟩, step62771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62772 : Forces 14 118 12 [1,3,0,0,0,9,8,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step108923 : Forces 14 118 13 [1,3,11,0,0,9,8,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step148059 : Forces 14 118 14 [1,3,11,12,0,9,8,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148060 : Forces 14 118 14 [1,3,11,12,13,9,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148061 : Forces 14 118 14 [1,3,11,12,0,9,8,13,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step148062 : Forces 14 118 14 [1,3,11,12,0,9,8,0,6,10,13,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step108924 : Forces 14 118 13 [1,3,11,12,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148060⟩, True.intro⟩, True.intro⟩, step148061⟩, True.intro⟩, True.intro⟩, step148062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148063 : Forces 14 118 14 [1,3,11,0,12,9,8,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148064 : Forces 14 118 14 [1,3,11,13,12,9,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148065 : Forces 14 118 14 [1,3,11,0,12,9,8,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148066 : Forces 14 118 14 [1,3,11,0,12,9,8,0,6,10,13,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step108925 : Forces 14 118 13 [1,3,11,0,12,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148065⟩, True.intro⟩, True.intro⟩, step148066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108926 : Forces 14 118 13 [1,3,11,0,0,9,8,12,6,10,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step108927 : Forces 14 118 13 [1,3,11,0,0,9,8,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62773 : Forces 14 118 12 [1,3,11,0,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108924⟩, step108925⟩, True.intro⟩, True.intro⟩, step108926⟩, True.intro⟩, True.intro⟩, step108927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108928 : Forces 14 118 13 [1,3,0,11,0,9,8,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108929 : Forces 14 118 13 [1,3,12,11,0,9,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108930 : Forces 14 118 13 [1,3,0,11,12,9,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step148067 : Forces 14 118 14 [1,3,0,11,0,9,8,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148068 : Forces 14 118 14 [1,3,13,11,0,9,8,12,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148069 : Forces 14 118 14 [1,3,0,11,13,9,8,12,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step148070 : Forces 14 118 14 [1,3,0,11,0,9,8,12,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108931 : Forces 14 118 13 [1,3,0,11,0,9,8,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step148067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148068⟩, True.intro⟩, step148069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108932 : Forces 14 118 13 [1,3,0,11,0,9,8,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62774 : Forces 14 118 12 [1,3,0,11,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108929⟩, True.intro⟩, step108930⟩, True.intro⟩, True.intro⟩, step108931⟩, True.intro⟩, True.intro⟩, step108932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108933 : Forces 14 118 13 [1,3,0,0,11,9,8,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108934 : Forces 14 118 13 [1,3,12,0,11,9,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108935 : Forces 14 118 13 [1,3,0,12,11,9,8,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108936 : Forces 14 118 13 [1,3,0,0,11,9,8,12,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108937 : Forces 14 118 13 [1,3,0,0,11,9,8,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62775 : Forces 14 118 12 [1,3,0,0,11,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108934⟩, step108935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108936⟩, True.intro⟩, True.intro⟩, step108937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62776 : Forces 14 118 12 [1,3,0,0,0,9,8,11,6,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62777 : Forces 14 118 12 [1,3,0,0,0,9,8,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32958 : Forces 14 118 11 [1,3,0,0,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62773⟩, step62774⟩, step62775⟩, True.intro⟩, True.intro⟩, step62776⟩, True.intro⟩, True.intro⟩, step62777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32959 : Forces 14 118 11 [1,3,0,0,0,9,8,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17564 : Forces 14 118 10 [1,3,0,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32954⟩, step32955⟩, step32956⟩, True.intro⟩, True.intro⟩, step32957⟩, True.intro⟩, step32958⟩, step32959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32960 : Forces 14 118 11 [1,3,0,0,0,0,8,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step32961 : Forces 14 118 11 [1,3,10,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b5ca52479a58841842082102),(1,p 0x1954a5247962108),(1,p 0x1754a5247962108),(1,p 0x5ca5286962108)] ?_
  decide +kernel

theorem step62778 : Forces 14 118 12 [1,3,0,10,0,0,8,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step62779 : Forces 14 118 12 [1,3,11,10,0,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108938 : Forces 14 118 13 [1,3,0,10,11,0,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108939 : Forces 14 118 13 [1,3,12,10,11,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108940 : Forces 14 118 13 [1,3,0,10,11,12,8,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step108941 : Forces 14 118 13 [1,3,0,10,11,0,8,9,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108942 : Forces 14 118 13 [1,3,0,10,11,0,8,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62780 : Forces 14 118 12 [1,3,0,10,11,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108939⟩, True.intro⟩, True.intro⟩, step108940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108941⟩, step108942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108943 : Forces 14 118 13 [1,3,0,10,0,11,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108944 : Forces 14 118 13 [1,3,12,10,0,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108945 : Forces 14 118 13 [1,3,0,10,12,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148071 : Forces 14 118 14 [1,3,0,10,0,11,8,9,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148072 : Forces 14 118 14 [1,3,13,10,0,11,8,9,6,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step148073 : Forces 14 118 14 [1,3,0,10,13,11,8,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148074 : Forces 14 118 14 [1,3,0,10,0,11,8,9,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108946 : Forces 14 118 13 [1,3,0,10,0,11,8,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148072⟩, True.intro⟩, step148073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108947 : Forces 14 118 13 [1,3,0,10,0,11,8,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62781 : Forces 14 118 12 [1,3,0,10,0,11,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108944⟩, True.intro⟩, step108945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108946⟩, step108947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62782 : Forces 14 118 12 [1,3,0,10,0,0,8,9,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step108948 : Forces 14 118 13 [1,3,0,10,0,0,8,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step108949 : Forces 14 118 13 [1,3,12,10,0,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148075 : Forces 14 118 14 [1,3,0,10,12,0,8,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148076 : Forces 14 118 14 [1,3,13,10,12,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step167064 : Forces 14 118 15 [1,3,0,10,12,13,8,9,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167065 : Forces 14 118 15 [1,3,14,10,12,13,8,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step167066 : Forces 14 118 15 [1,3,0,10,12,13,8,9,6,14,11,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step148077 : Forces 14 118 14 [1,3,0,10,12,13,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step167064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148078 : Forces 14 118 14 [1,3,0,10,12,0,8,9,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step108950 : Forces 14 118 13 [1,3,0,10,12,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148076⟩, True.intro⟩, True.intro⟩, step148077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148079 : Forces 14 118 14 [1,3,0,10,0,12,8,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148080 : Forces 14 118 14 [1,3,13,10,0,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148081 : Forces 14 118 14 [1,3,0,10,13,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148082 : Forces 14 118 14 [1,3,0,10,0,12,8,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step108951 : Forces 14 118 13 [1,3,0,10,0,12,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148080⟩, True.intro⟩, step148081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108952 : Forces 14 118 13 [1,3,0,10,0,0,8,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62783 : Forces 14 118 12 [1,3,0,10,0,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108949⟩, True.intro⟩, step108950⟩, step108951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32962 : Forces 14 118 11 [1,3,0,10,0,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62779⟩, True.intro⟩, step62780⟩, step62781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62782⟩, step62783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62784 : Forces 14 118 12 [1,3,0,0,10,0,8,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step62785 : Forces 14 118 12 [1,3,11,0,10,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108953 : Forces 14 118 13 [1,3,0,11,10,0,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108954 : Forces 14 118 13 [1,3,12,11,10,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step148083 : Forces 14 118 14 [1,3,0,11,10,12,8,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148084 : Forces 14 118 14 [1,3,13,11,10,12,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step148085 : Forces 14 118 14 [1,3,0,11,10,12,8,9,6,13,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148086 : Forces 14 118 14 [1,3,0,11,10,12,8,9,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108955 : Forces 14 118 13 [1,3,0,11,10,12,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148085⟩, step148086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108956 : Forces 14 118 13 [1,3,0,11,10,0,8,9,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108957 : Forces 14 118 13 [1,3,0,11,10,0,8,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62786 : Forces 14 118 12 [1,3,0,11,10,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108954⟩, True.intro⟩, True.intro⟩, step108955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108956⟩, step108957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108958 : Forces 14 118 13 [1,3,0,0,10,11,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108959 : Forces 14 118 13 [1,3,12,0,10,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step148087 : Forces 14 118 14 [1,3,0,12,10,11,8,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148088 : Forces 14 118 14 [1,3,13,12,10,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step148089 : Forces 14 118 14 [1,3,0,12,10,11,8,9,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step167067 : Forces 14 118 15 [1,3,0,12,10,11,8,9,6,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step167068 : Forces 14 118 15 [1,3,14,12,10,11,8,9,6,0,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step167069 : Forces 14 118 15 [1,3,0,12,10,11,8,9,6,14,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step148090 : Forces 14 118 14 [1,3,0,12,10,11,8,9,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step167067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108960 : Forces 14 118 13 [1,3,0,12,10,11,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148089⟩, step148090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108961 : Forces 14 118 13 [1,3,0,0,10,11,8,9,6,12,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108962 : Forces 14 118 13 [1,3,0,0,10,11,8,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62787 : Forces 14 118 12 [1,3,0,0,10,11,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108959⟩, step108960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108961⟩, step108962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62788 : Forces 14 118 12 [1,3,0,0,10,0,8,9,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step108963 : Forces 14 118 13 [1,3,0,0,10,0,8,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step108964 : Forces 14 118 13 [1,3,12,0,10,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148091 : Forces 14 118 14 [1,3,0,12,10,0,8,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148092 : Forces 14 118 14 [1,3,13,12,10,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148093 : Forces 14 118 14 [1,3,0,12,10,13,8,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148094 : Forces 14 118 14 [1,3,0,12,10,0,8,9,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step108965 : Forces 14 118 13 [1,3,0,12,10,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148092⟩, True.intro⟩, True.intro⟩, step148093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148095 : Forces 14 118 14 [1,3,0,0,10,12,8,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148096 : Forces 14 118 14 [1,3,13,0,10,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148097 : Forces 14 118 14 [1,3,0,13,10,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148098 : Forces 14 118 14 [1,3,0,0,10,12,8,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step108966 : Forces 14 118 13 [1,3,0,0,10,12,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148096⟩, step148097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108967 : Forces 14 118 13 [1,3,0,0,10,0,8,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62789 : Forces 14 118 12 [1,3,0,0,10,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108964⟩, step108965⟩, True.intro⟩, step108966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32963 : Forces 14 118 11 [1,3,0,0,10,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62785⟩, step62786⟩, True.intro⟩, step62787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62788⟩, step62789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62790 : Forces 14 118 12 [1,3,0,0,0,10,8,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step62791 : Forces 14 118 12 [1,3,11,0,0,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108968 : Forces 14 118 13 [1,3,0,11,0,10,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108969 : Forces 14 118 13 [1,3,12,11,0,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108970 : Forces 14 118 13 [1,3,0,11,12,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step108971 : Forces 14 118 13 [1,3,0,11,0,10,8,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108972 : Forces 14 118 13 [1,3,0,11,0,10,8,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62792 : Forces 14 118 12 [1,3,0,11,0,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108969⟩, True.intro⟩, step108970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108971⟩, step108972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108973 : Forces 14 118 13 [1,3,0,0,11,10,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108974 : Forces 14 118 13 [1,3,12,0,11,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108975 : Forces 14 118 13 [1,3,0,12,11,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step108976 : Forces 14 118 13 [1,3,0,0,11,10,8,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108977 : Forces 14 118 13 [1,3,0,0,11,10,8,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62793 : Forces 14 118 12 [1,3,0,0,11,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108974⟩, step108975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108976⟩, step108977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62794 : Forces 14 118 12 [1,3,0,0,0,10,8,9,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step62795 : Forces 14 118 12 [1,3,0,0,0,10,8,9,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32964 : Forces 14 118 11 [1,3,0,0,0,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62791⟩, step62792⟩, step62793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62794⟩, step62795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32965 : Forces 14 118 11 [1,3,0,0,0,0,8,9,6,10,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step32966 : Forces 14 118 11 [1,3,0,0,0,0,8,9,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17565 : Forces 14 118 10 [1,3,0,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32961⟩, step32962⟩, step32963⟩, step32964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32965⟩, step32966⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
