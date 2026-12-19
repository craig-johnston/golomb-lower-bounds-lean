import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30184 : Forces 14 118 11 [1,3,0,7,0,0,0,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step30185 : Forces 14 118 11 [1,3,10,7,0,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step30186 : Forces 14 118 11 [1,3,0,7,10,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step55635 : Forces 14 118 12 [1,3,0,7,0,10,0,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55636 : Forces 14 118 12 [1,3,11,7,0,10,0,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95924 : Forces 14 118 13 [1,3,0,7,11,10,0,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95925 : Forces 14 118 13 [1,3,12,7,11,10,0,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137893 : Forces 14 118 14 [1,3,0,7,11,10,12,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137894 : Forces 14 118 14 [1,3,13,7,11,10,12,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137895 : Forces 14 118 14 [1,3,0,7,11,10,12,13,5,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step137896 : Forces 14 118 14 [1,3,0,7,11,10,12,0,5,13,9,6,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step95926 : Forces 14 118 13 [1,3,0,7,11,10,12,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137895⟩, True.intro⟩, step137896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95927 : Forces 14 118 13 [1,3,0,7,11,10,0,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95928 : Forces 14 118 13 [1,3,0,7,11,10,0,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55637 : Forces 14 118 12 [1,3,0,7,11,10,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step95924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95926⟩, step95927⟩, True.intro⟩, step95928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95929 : Forces 14 118 13 [1,3,0,7,0,10,11,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95930 : Forces 14 118 13 [1,3,12,7,0,10,11,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137897 : Forces 14 118 14 [1,3,0,7,12,10,11,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137898 : Forces 14 118 14 [1,3,13,7,12,10,11,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137899 : Forces 14 118 14 [1,3,0,7,12,10,11,13,5,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step137900 : Forces 14 118 14 [1,3,0,7,12,10,11,0,5,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step95931 : Forces 14 118 13 [1,3,0,7,12,10,11,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137899⟩, True.intro⟩, step137900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95932 : Forces 14 118 13 [1,3,0,7,0,10,11,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95933 : Forces 14 118 13 [1,3,0,7,0,10,11,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55638 : Forces 14 118 12 [1,3,0,7,0,10,11,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step95929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95930⟩, True.intro⟩, step95931⟩, True.intro⟩, True.intro⟩, step95932⟩, True.intro⟩, step95933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95934 : Forces 14 118 13 [1,3,0,7,0,10,0,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95935 : Forces 14 118 13 [1,3,12,7,0,10,0,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137901 : Forces 14 118 14 [1,3,0,7,12,10,0,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step137902 : Forces 14 118 14 [1,3,13,7,12,10,0,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137903 : Forces 14 118 14 [1,3,0,7,12,10,13,11,5,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step137904 : Forces 14 118 14 [1,3,0,7,12,10,0,11,5,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step95936 : Forces 14 118 13 [1,3,0,7,12,10,0,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137903⟩, True.intro⟩, True.intro⟩, step137904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137905 : Forces 14 118 14 [1,3,0,7,0,10,12,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137906 : Forces 14 118 14 [1,3,13,7,0,10,12,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137907 : Forces 14 118 14 [1,3,0,7,13,10,12,11,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step137908 : Forces 14 118 14 [1,3,0,7,0,10,12,11,5,13,9,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step95937 : Forces 14 118 13 [1,3,0,7,0,10,12,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137906⟩, True.intro⟩, step137907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95938 : Forces 14 118 13 [1,3,0,7,0,10,0,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55639 : Forces 14 118 12 [1,3,0,7,0,10,0,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step95934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95935⟩, True.intro⟩, step95936⟩, True.intro⟩, step95937⟩, True.intro⟩, True.intro⟩, step95938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55640 : Forces 14 118 12 [1,3,0,7,0,10,0,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30187 : Forces 14 118 11 [1,3,0,7,0,10,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step55635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55636⟩, True.intro⟩, step55637⟩, True.intro⟩, step55638⟩, step55639⟩, True.intro⟩, step55640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55641 : Forces 14 118 12 [1,3,0,7,0,0,10,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55642 : Forces 14 118 12 [1,3,11,7,0,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95939 : Forces 14 118 13 [1,3,0,7,11,0,10,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95940 : Forces 14 118 13 [1,3,12,7,11,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137909 : Forces 14 118 14 [1,3,0,7,11,12,10,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137910 : Forces 14 118 14 [1,3,13,7,11,12,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137911 : Forces 14 118 14 [1,3,0,7,11,12,10,13,5,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step137912 : Forces 14 118 14 [1,3,0,7,11,12,10,0,5,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step95941 : Forces 14 118 13 [1,3,0,7,11,12,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137911⟩, True.intro⟩, step137912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95942 : Forces 14 118 13 [1,3,0,7,11,0,10,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95943 : Forces 14 118 13 [1,3,0,7,11,0,10,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55643 : Forces 14 118 12 [1,3,0,7,11,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step95939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95940⟩, True.intro⟩, True.intro⟩, step95941⟩, True.intro⟩, step95942⟩, True.intro⟩, step95943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95944 : Forces 14 118 13 [1,3,0,7,0,11,10,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95945 : Forces 14 118 13 [1,3,12,7,0,11,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137913 : Forces 14 118 14 [1,3,0,7,12,11,10,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137914 : Forces 14 118 14 [1,3,13,7,12,11,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137915 : Forces 14 118 14 [1,3,0,7,12,11,10,13,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step137916 : Forces 14 118 14 [1,3,0,7,12,11,10,0,5,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step95946 : Forces 14 118 13 [1,3,0,7,12,11,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137915⟩, True.intro⟩, step137916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95947 : Forces 14 118 13 [1,3,0,7,0,11,10,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95948 : Forces 14 118 13 [1,3,0,7,0,11,10,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55644 : Forces 14 118 12 [1,3,0,7,0,11,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step95944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95945⟩, True.intro⟩, step95946⟩, True.intro⟩, True.intro⟩, step95947⟩, True.intro⟩, step95948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95949 : Forces 14 118 13 [1,3,0,7,0,0,10,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95950 : Forces 14 118 13 [1,3,12,7,0,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137917 : Forces 14 118 14 [1,3,0,7,12,0,10,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137918 : Forces 14 118 14 [1,3,13,7,12,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163942 : Forces 14 118 15 [1,3,0,7,12,13,10,11,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163943 : Forces 14 118 15 [1,3,14,7,12,13,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163944 : Forces 14 118 15 [1,3,0,7,12,13,10,11,5,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step137919 : Forces 14 118 14 [1,3,0,7,12,13,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137920 : Forces 14 118 14 [1,3,0,7,12,0,10,11,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step95951 : Forces 14 118 13 [1,3,0,7,12,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137918⟩, True.intro⟩, True.intro⟩, step137919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137921 : Forces 14 118 14 [1,3,0,7,0,12,10,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137922 : Forces 14 118 14 [1,3,13,7,0,12,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163945 : Forces 14 118 15 [1,3,0,7,13,12,10,11,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163946 : Forces 14 118 15 [1,3,14,7,13,12,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163947 : Forces 14 118 15 [1,3,0,7,13,12,10,11,5,14,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x34518828c2),(2,p 0x24418820c2),(2,p 0x1c318818c2)] ?_
  decide +kernel

theorem step137923 : Forces 14 118 14 [1,3,0,7,13,12,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137924 : Forces 14 118 14 [1,3,0,7,0,12,10,11,5,13,9,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95952 : Forces 14 118 13 [1,3,0,7,0,12,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137922⟩, True.intro⟩, step137923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95953 : Forces 14 118 13 [1,3,0,7,0,0,10,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55645 : Forces 14 118 12 [1,3,0,7,0,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step95949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95950⟩, True.intro⟩, step95951⟩, step95952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55646 : Forces 14 118 12 [1,3,0,7,0,0,10,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30188 : Forces 14 118 11 [1,3,0,7,0,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step55641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55642⟩, True.intro⟩, step55643⟩, step55644⟩, True.intro⟩, step55645⟩, True.intro⟩, step55646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30189 : Forces 14 118 11 [1,3,0,7,0,0,0,10,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30190 : Forces 14 118 11 [1,3,0,7,0,0,0,0,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16390 : Forces 14 118 10 [1,3,0,7,0,0,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step30184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30185⟩, True.intro⟩, step30186⟩, step30187⟩, step30188⟩, step30189⟩, True.intro⟩, step30190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16391 : Forces 14 118 10 [1,3,0,0,7,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step30191 : Forces 14 118 11 [1,3,9,0,7,0,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step30192 : Forces 14 118 11 [1,3,9,10,7,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step30193 : Forces 14 118 11 [1,3,9,0,7,10,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(690,p 0x6db35492ea92730939478c41862083102),(1034,p 0x36a94a4933c73982108),(345,p 0x294a2239ce)] ?_
  decide +kernel

theorem step55647 : Forces 14 118 12 [1,3,9,0,7,0,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step55648 : Forces 14 118 12 [1,3,9,11,7,0,10,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step163948 : Forces 14 118 15 [1,3,9,0,7,11,10,0,5,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step163949 : Forces 14 118 15 [1,3,9,14,7,11,10,0,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step174897 : Forces 14 118 16 [1,3,9,0,7,11,10,14,5,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step174898 : Forces 14 118 16 [1,3,9,15,7,11,10,14,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step181553 : Forces 14 118 17 [1,3,9,0,7,11,10,14,5,15,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181554 : Forces 14 118 17 [1,3,9,16,7,11,10,14,5,15,0,6,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step181555 : Forces 14 118 17 [1,3,9,0,7,11,10,14,5,15,16,6,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step174899 : Forces 14 118 16 [1,3,9,0,7,11,10,14,5,15,0,6,2] [] Required := by
  refine splitGap ?_ step181553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174900 : Forces 14 118 16 [1,3,9,0,7,11,10,14,5,0,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163950 : Forces 14 118 15 [1,3,9,0,7,11,10,14,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step174897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174899⟩, step174900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174901 : Forces 14 118 16 [1,3,9,0,7,11,10,0,5,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174902 : Forces 14 118 16 [1,3,9,15,7,11,10,0,5,14,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step181556 : Forces 14 118 17 [1,3,9,0,7,11,10,15,5,14,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181557 : Forces 14 118 17 [1,3,9,16,7,11,10,15,5,14,0,6,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step181558 : Forces 14 118 17 [1,3,9,0,7,11,10,15,5,14,16,6,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174903 : Forces 14 118 16 [1,3,9,0,7,11,10,15,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step181556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174904 : Forces 14 118 16 [1,3,9,0,7,11,10,0,5,14,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163951 : Forces 14 118 15 [1,3,9,0,7,11,10,0,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step174901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174903⟩, True.intro⟩, True.intro⟩, step174904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174905 : Forces 14 118 16 [1,3,9,0,7,11,10,0,5,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step174906 : Forces 14 118 16 [1,3,9,15,7,11,10,0,5,0,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step174907 : Forces 14 118 16 [1,3,9,0,7,11,10,15,5,0,14,6,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step174908 : Forces 14 118 16 [1,3,9,0,7,11,10,0,5,15,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step163952 : Forces 14 118 15 [1,3,9,0,7,11,10,0,5,0,14,6,2] [] Required := by
  refine splitGap ?_ step174905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174907⟩, True.intro⟩, step174908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137925 : Forces 14 118 14 [1,3,9,0,7,11,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step163948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163950⟩, True.intro⟩, step163951⟩, step163952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95954 : Forces 14 118 13 [1,3,9,0,7,11,10,0,5,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step137925
  decide +kernel

theorem step55649 : Forces 14 118 12 [1,3,9,0,7,11,10,0,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step95954
  decide +kernel

theorem step55650 : Forces 14 118 12 [1,3,9,0,7,0,10,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step55651 : Forces 14 118 12 [1,3,9,0,7,0,10,0,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step163953 : Forces 14 118 15 [1,3,9,0,7,0,10,0,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step163954 : Forces 14 118 15 [1,3,9,14,7,0,10,0,5,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0xd96a493250722398a),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step174909 : Forces 14 118 16 [1,3,9,0,7,14,10,0,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step174910 : Forces 14 118 16 [1,3,9,15,7,14,10,0,5,0,11,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step181559 : Forces 14 118 17 [1,3,9,0,7,14,10,15,5,0,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c78c41852082902),(2,p 0xd94a48a52068841842082102),(2,p 0xa5282108)] ?_
  decide +kernel

theorem step181560 : Forces 14 118 17 [1,3,9,16,7,14,10,15,5,0,11,6,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step181561 : Forces 14 118 17 [1,3,9,0,7,14,10,15,5,16,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step174911 : Forces 14 118 16 [1,3,9,0,7,14,10,15,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step181559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174912 : Forces 14 118 16 [1,3,9,0,7,14,10,0,5,15,11,6,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step163955 : Forces 14 118 15 [1,3,9,0,7,14,10,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174911⟩, True.intro⟩, step174912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163956 : Forces 14 118 15 [1,3,9,0,7,0,10,14,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step163957 : Forces 14 118 15 [1,3,9,0,7,0,10,0,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137926 : Forces 14 118 14 [1,3,9,0,7,0,10,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step163953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163954⟩, True.intro⟩, step163955⟩, True.intro⟩, step163956⟩, True.intro⟩, step163957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95955 : Forces 14 118 13 [1,3,9,0,7,0,10,0,5,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step137926
  decide +kernel

theorem step55652 : Forces 14 118 12 [1,3,9,0,7,0,10,0,5,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step95955
  decide +kernel

theorem step30194 : Forces 14 118 11 [1,3,9,0,7,0,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55648⟩, True.intro⟩, step55649⟩, True.intro⟩, step55650⟩, True.intro⟩, step55651⟩, step55652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30195 : Forces 14 118 11 [1,3,9,0,7,0,0,10,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step30196 : Forces 14 118 11 [1,3,9,0,7,0,0,0,5,10,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad25d54c831478c41852082902),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step30197 : Forces 14 118 11 [1,3,9,0,7,0,0,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x14a5133c63182108),(2500,p 0x1e318c)] ?_
  decide +kernel

theorem step16392 : Forces 14 118 10 [1,3,9,0,7,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30192⟩, True.intro⟩, step30193⟩, step30194⟩, step30195⟩, True.intro⟩, step30196⟩, step30197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30198 : Forces 14 118 11 [1,3,0,9,7,0,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step30199 : Forces 14 118 11 [1,3,10,9,7,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step30200 : Forces 14 118 11 [1,3,0,9,7,10,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step55653 : Forces 14 118 12 [1,3,0,9,7,0,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55654 : Forces 14 118 12 [1,3,11,9,7,0,10,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step55655 : Forces 14 118 12 [1,3,0,9,7,11,10,0,5,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55656 : Forces 14 118 12 [1,3,0,9,7,0,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step55657 : Forces 14 118 12 [1,3,0,9,7,0,10,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step95956 : Forces 14 118 13 [1,3,0,9,7,0,10,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95957 : Forces 14 118 13 [1,3,12,9,7,0,10,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step95958 : Forces 14 118 13 [1,3,0,9,7,12,10,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step95959 : Forces 14 118 13 [1,3,0,9,7,0,10,12,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step95960 : Forces 14 118 13 [1,3,0,9,7,0,10,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55658 : Forces 14 118 12 [1,3,0,9,7,0,10,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95957⟩, True.intro⟩, True.intro⟩, step95958⟩, True.intro⟩, step95959⟩, True.intro⟩, step95960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30201 : Forces 14 118 11 [1,3,0,9,7,0,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55654⟩, True.intro⟩, True.intro⟩, step55655⟩, True.intro⟩, step55656⟩, True.intro⟩, step55657⟩, step55658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55659 : Forces 14 118 12 [1,3,0,9,7,0,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step55660 : Forces 14 118 12 [1,3,11,9,7,0,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step55661 : Forces 14 118 12 [1,3,0,9,7,11,0,10,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95961 : Forces 14 118 13 [1,3,0,9,7,0,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95962 : Forces 14 118 13 [1,3,12,9,7,0,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95963 : Forces 14 118 13 [1,3,0,9,7,12,11,10,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step95964 : Forces 14 118 13 [1,3,0,9,7,0,11,10,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step137927 : Forces 14 118 14 [1,3,0,9,7,0,11,10,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137928 : Forces 14 118 14 [1,3,13,9,7,0,11,10,5,0,12,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step137929 : Forces 14 118 14 [1,3,0,9,7,13,11,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step137930 : Forces 14 118 14 [1,3,0,9,7,0,11,10,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step95965 : Forces 14 118 13 [1,3,0,9,7,0,11,10,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step137927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137928⟩, True.intro⟩, True.intro⟩, step137929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55662 : Forces 14 118 12 [1,3,0,9,7,0,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95962⟩, True.intro⟩, True.intro⟩, step95963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95964⟩, step95965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55663 : Forces 14 118 12 [1,3,0,9,7,0,0,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step95966 : Forces 14 118 13 [1,3,0,9,7,0,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step95967 : Forces 14 118 13 [1,3,12,9,7,0,0,10,5,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95968 : Forces 14 118 13 [1,3,0,9,7,12,0,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step137931 : Forces 14 118 14 [1,3,0,9,7,0,12,10,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137932 : Forces 14 118 14 [1,3,13,9,7,0,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137933 : Forces 14 118 14 [1,3,0,9,7,13,12,10,5,0,11,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step137934 : Forces 14 118 14 [1,3,0,9,7,0,12,10,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step95969 : Forces 14 118 13 [1,3,0,9,7,0,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step137931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137932⟩, True.intro⟩, True.intro⟩, step137933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95970 : Forces 14 118 13 [1,3,0,9,7,0,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55664 : Forces 14 118 12 [1,3,0,9,7,0,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95967⟩, True.intro⟩, True.intro⟩, step95968⟩, step95969⟩, True.intro⟩, True.intro⟩, step95970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30202 : Forces 14 118 11 [1,3,0,9,7,0,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55660⟩, True.intro⟩, True.intro⟩, step55661⟩, step55662⟩, True.intro⟩, True.intro⟩, step55663⟩, step55664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30203 : Forces 14 118 11 [1,3,0,9,7,0,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step30204 : Forces 14 118 11 [1,3,0,9,7,0,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step16393 : Forces 14 118 10 [1,3,0,9,7,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30199⟩, True.intro⟩, True.intro⟩, step30200⟩, step30201⟩, step30202⟩, True.intro⟩, step30203⟩, step30204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30205 : Forces 14 118 11 [1,3,0,0,7,9,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step30206 : Forces 14 118 11 [1,3,10,0,7,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(690,p 0x6db35492ea92730939478c41862083102),(1034,p 0x36a94a4933c73982108),(345,p 0x294a2239ce)] ?_
  decide +kernel

theorem step30207 : Forces 14 118 11 [1,3,0,10,7,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step55665 : Forces 14 118 12 [1,3,0,0,7,9,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step95971 : Forces 14 118 13 [1,3,11,0,7,9,10,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step95972 : Forces 14 118 13 [1,3,11,12,7,9,10,0,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step95973 : Forces 14 118 13 [1,3,11,0,7,9,10,12,5,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242108),(667,p 0x1954a5242108)] ?_
  decide +kernel

theorem step137935 : Forces 14 118 14 [1,3,11,0,7,9,10,0,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step137936 : Forces 14 118 14 [1,3,11,13,7,9,10,0,5,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step137937 : Forces 14 118 14 [1,3,11,0,7,9,10,13,5,12,0,6,2] [] Required := by
  refine priced 9997 [(769,p 0x1b356a1ab48b5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step137938 : Forces 14 118 14 [1,3,11,0,7,9,10,0,5,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step95974 : Forces 14 118 13 [1,3,11,0,7,9,10,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step137935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137937⟩, True.intro⟩, True.intro⟩, step137938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95975 : Forces 14 118 13 [1,3,11,0,7,9,10,0,5,0,12,6,2] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830941478c41862083102),(2353,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step55666 : Forces 14 118 12 [1,3,11,0,7,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95973⟩, True.intro⟩, step95974⟩, step95975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55667 : Forces 14 118 12 [1,3,0,11,7,9,10,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step55668 : Forces 14 118 12 [1,3,0,0,7,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55669 : Forces 14 118 12 [1,3,0,0,7,9,10,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step55670 : Forces 14 118 12 [1,3,0,0,7,9,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30208 : Forces 14 118 11 [1,3,0,0,7,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55666⟩, step55667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55668⟩, True.intro⟩, step55669⟩, step55670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55671 : Forces 14 118 12 [1,3,0,0,7,9,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step55672 : Forces 14 118 12 [1,3,11,0,7,9,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step55673 : Forces 14 118 12 [1,3,0,11,7,9,0,10,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95976 : Forces 14 118 13 [1,3,0,0,7,9,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step95977 : Forces 14 118 13 [1,3,12,0,7,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95978 : Forces 14 118 13 [1,3,0,12,7,9,11,10,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step95979 : Forces 14 118 13 [1,3,0,0,7,9,11,10,5,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step95980 : Forces 14 118 13 [1,3,0,0,7,9,11,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55674 : Forces 14 118 12 [1,3,0,0,7,9,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95977⟩, step95978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95979⟩, step95980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55675 : Forces 14 118 12 [1,3,0,0,7,9,0,10,5,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step95981 : Forces 14 118 13 [1,3,0,0,7,9,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step95982 : Forces 14 118 13 [1,3,12,0,7,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95983 : Forces 14 118 13 [1,3,0,12,7,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step137939 : Forces 14 118 14 [1,3,0,0,7,9,12,10,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step137940 : Forces 14 118 14 [1,3,13,0,7,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137941 : Forces 14 118 14 [1,3,0,13,7,9,12,10,5,0,11,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step137942 : Forces 14 118 14 [1,3,0,0,7,9,12,10,5,13,11,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step95984 : Forces 14 118 13 [1,3,0,0,7,9,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step137939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137940⟩, step137941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95985 : Forces 14 118 13 [1,3,0,0,7,9,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55676 : Forces 14 118 12 [1,3,0,0,7,9,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95982⟩, step95983⟩, True.intro⟩, True.intro⟩, step95984⟩, True.intro⟩, True.intro⟩, step95985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30209 : Forces 14 118 11 [1,3,0,0,7,9,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55672⟩, step55673⟩, True.intro⟩, True.intro⟩, step55674⟩, True.intro⟩, True.intro⟩, step55675⟩, step55676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55677 : Forces 14 118 12 [1,3,0,0,7,9,0,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step55678 : Forces 14 118 12 [1,3,11,0,7,9,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55679 : Forces 14 118 12 [1,3,0,11,7,9,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step95986 : Forces 14 118 13 [1,3,0,0,7,9,11,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step95987 : Forces 14 118 13 [1,3,12,0,7,9,11,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step95988 : Forces 14 118 13 [1,3,0,12,7,9,11,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95989 : Forces 14 118 13 [1,3,0,0,7,9,11,12,5,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step95990 : Forces 14 118 13 [1,3,0,0,7,9,11,0,5,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55680 : Forces 14 118 12 [1,3,0,0,7,9,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step95986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95987⟩, step95988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95989⟩, True.intro⟩, True.intro⟩, step95990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55681 : Forces 14 118 12 [1,3,0,0,7,9,0,11,5,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55682 : Forces 14 118 12 [1,3,0,0,7,9,0,0,5,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e60e728d24418820c2)] ?_
  decide +kernel

theorem step30210 : Forces 14 118 11 [1,3,0,0,7,9,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55678⟩, step55679⟩, True.intro⟩, True.intro⟩, step55680⟩, step55681⟩, True.intro⟩, True.intro⟩, step55682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30211 : Forces 14 118 11 [1,3,0,0,7,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step16394 : Forces 14 118 10 [1,3,0,0,7,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30206⟩, step30207⟩, True.intro⟩, True.intro⟩, step30208⟩, step30209⟩, True.intro⟩, step30210⟩, step30211⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
