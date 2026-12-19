import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31497 : Forces 14 118 11 [1,3,0,6,0,8,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31498 : Forces 14 118 11 [1,3,10,6,0,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step57768 : Forces 14 118 12 [1,3,0,6,10,8,9,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step57769 : Forces 14 118 12 [1,3,11,6,10,8,9,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step98896 : Forces 14 118 13 [1,3,0,6,10,8,9,11,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step98897 : Forces 14 118 13 [1,3,12,6,10,8,9,11,0,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step98898 : Forces 14 118 13 [1,3,0,6,10,8,9,11,12,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step98899 : Forces 14 118 13 [1,3,0,6,10,8,9,11,0,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8d94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step98900 : Forces 14 118 13 [1,3,0,6,10,8,9,11,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57770 : Forces 14 118 12 [1,3,0,6,10,8,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98898⟩, step98899⟩, step98900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98901 : Forces 14 118 13 [1,3,0,6,10,8,9,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step98902 : Forces 14 118 13 [1,3,12,6,10,8,9,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step98903 : Forces 14 118 13 [1,3,0,6,10,8,9,12,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step98904 : Forces 14 118 13 [1,3,0,6,10,8,9,0,11,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step98905 : Forces 14 118 13 [1,3,0,6,10,8,9,0,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57771 : Forces 14 118 12 [1,3,0,6,10,8,9,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step98901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98903⟩, True.intro⟩, step98904⟩, step98905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98906 : Forces 14 118 13 [1,3,0,6,10,8,9,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step98907 : Forces 14 118 13 [1,3,12,6,10,8,9,0,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step98908 : Forces 14 118 13 [1,3,0,6,10,8,9,12,0,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8d94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step98909 : Forces 14 118 13 [1,3,0,6,10,8,9,0,12,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step98910 : Forces 14 118 13 [1,3,0,6,10,8,9,0,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57772 : Forces 14 118 12 [1,3,0,6,10,8,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step98906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98908⟩, step98909⟩, True.intro⟩, step98910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57773 : Forces 14 118 12 [1,3,0,6,10,8,9,0,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step31499 : Forces 14 118 11 [1,3,0,6,10,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57770⟩, step57771⟩, step57772⟩, step57773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57774 : Forces 14 118 12 [1,3,0,6,0,8,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step57775 : Forces 14 118 12 [1,3,11,6,0,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57776 : Forces 14 118 12 [1,3,0,6,11,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step98911 : Forces 14 118 13 [1,3,0,6,0,8,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step98912 : Forces 14 118 13 [1,3,12,6,0,8,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step139884 : Forces 14 118 14 [1,3,0,6,12,8,9,10,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step139885 : Forces 14 118 14 [1,3,13,6,12,8,9,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step165161 : Forces 14 118 15 [1,3,0,6,12,8,9,10,11,13,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165162 : Forces 14 118 15 [1,3,14,6,12,8,9,10,11,13,0,5,2] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step165163 : Forces 14 118 15 [1,3,0,6,12,8,9,10,11,13,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step139886 : Forces 14 118 14 [1,3,0,6,12,8,9,10,11,13,0,5,2] [] Required := by
  refine splitGap ?_ step165161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139887 : Forces 14 118 14 [1,3,0,6,12,8,9,10,11,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step98913 : Forces 14 118 13 [1,3,0,6,12,8,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step139884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139886⟩, step139887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139888 : Forces 14 118 14 [1,3,0,6,0,8,9,10,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139889 : Forces 14 118 14 [1,3,13,6,0,8,9,10,11,12,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step139890 : Forces 14 118 14 [1,3,0,6,13,8,9,10,11,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139891 : Forces 14 118 14 [1,3,0,6,0,8,9,10,11,12,13,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step98914 : Forces 14 118 13 [1,3,0,6,0,8,9,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step139888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139889⟩, True.intro⟩, step139890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98915 : Forces 14 118 13 [1,3,0,6,0,8,9,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57777 : Forces 14 118 12 [1,3,0,6,0,8,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step98911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98912⟩, True.intro⟩, step98913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98914⟩, step98915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98916 : Forces 14 118 13 [1,3,0,6,0,8,9,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step98917 : Forces 14 118 13 [1,3,12,6,0,8,9,10,0,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e3148),(1,p 0x1b2d6a2a525025271e3148)] ?_
  decide +kernel

theorem step139892 : Forces 14 118 14 [1,3,0,6,12,8,9,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step139893 : Forces 14 118 14 [1,3,13,6,12,8,9,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step165164 : Forces 14 118 15 [1,3,0,6,12,8,9,10,13,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165165 : Forces 14 118 15 [1,3,14,6,12,8,9,10,13,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step165166 : Forces 14 118 15 [1,3,0,6,12,8,9,10,13,11,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step139894 : Forces 14 118 14 [1,3,0,6,12,8,9,10,13,11,0,5,2] [] Required := by
  refine splitGap ?_ step165164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139895 : Forces 14 118 14 [1,3,0,6,12,8,9,10,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step98918 : Forces 14 118 13 [1,3,0,6,12,8,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step139892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139894⟩, True.intro⟩, step139895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139896 : Forces 14 118 14 [1,3,0,6,0,8,9,10,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139897 : Forces 14 118 14 [1,3,13,6,0,8,9,10,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step139898 : Forces 14 118 14 [1,3,0,6,13,8,9,10,12,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139899 : Forces 14 118 14 [1,3,0,6,0,8,9,10,12,11,13,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98919 : Forces 14 118 13 [1,3,0,6,0,8,9,10,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step139896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139897⟩, True.intro⟩, step139898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98920 : Forces 14 118 13 [1,3,0,6,0,8,9,10,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57778 : Forces 14 118 12 [1,3,0,6,0,8,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step98916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98917⟩, True.intro⟩, step98918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98919⟩, True.intro⟩, step98920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98921 : Forces 14 118 13 [1,3,0,6,0,8,9,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step98922 : Forces 14 118 13 [1,3,12,6,0,8,9,10,0,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step98923 : Forces 14 118 13 [1,3,0,6,12,8,9,10,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step139900 : Forces 14 118 14 [1,3,0,6,0,8,9,10,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139901 : Forces 14 118 14 [1,3,13,6,0,8,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139902 : Forces 14 118 14 [1,3,0,6,13,8,9,10,12,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139903 : Forces 14 118 14 [1,3,0,6,0,8,9,10,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98924 : Forces 14 118 13 [1,3,0,6,0,8,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step139900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139901⟩, True.intro⟩, step139902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139904 : Forces 14 118 14 [1,3,0,6,0,8,9,10,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step139905 : Forces 14 118 14 [1,3,13,6,0,8,9,10,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139906 : Forces 14 118 14 [1,3,0,6,13,8,9,10,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step139907 : Forces 14 118 14 [1,3,0,6,0,8,9,10,13,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step98925 : Forces 14 118 13 [1,3,0,6,0,8,9,10,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step139904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139905⟩, True.intro⟩, step139906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57779 : Forces 14 118 12 [1,3,0,6,0,8,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step98921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98922⟩, True.intro⟩, step98923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98924⟩, step98925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31500 : Forces 14 118 11 [1,3,0,6,0,8,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57775⟩, True.intro⟩, step57776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57777⟩, step57778⟩, step57779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57780 : Forces 14 118 12 [1,3,0,6,0,8,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57781 : Forces 14 118 12 [1,3,11,6,0,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57782 : Forces 14 118 12 [1,3,0,6,11,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step98926 : Forces 14 118 13 [1,3,0,6,0,8,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step98927 : Forces 14 118 13 [1,3,12,6,0,8,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step98928 : Forces 14 118 13 [1,3,0,6,12,8,9,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139908 : Forces 14 118 14 [1,3,0,6,0,8,9,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139909 : Forces 14 118 14 [1,3,13,6,0,8,9,11,10,12,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step139910 : Forces 14 118 14 [1,3,0,6,13,8,9,11,10,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139911 : Forces 14 118 14 [1,3,0,6,0,8,9,11,10,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step98929 : Forces 14 118 13 [1,3,0,6,0,8,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step139908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139909⟩, True.intro⟩, step139910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98930 : Forces 14 118 13 [1,3,0,6,0,8,9,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57783 : Forces 14 118 12 [1,3,0,6,0,8,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98927⟩, True.intro⟩, step98928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98929⟩, step98930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98931 : Forces 14 118 13 [1,3,0,6,0,8,9,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98932 : Forces 14 118 13 [1,3,12,6,0,8,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step139912 : Forces 14 118 14 [1,3,0,6,12,8,9,0,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step139913 : Forces 14 118 14 [1,3,13,6,12,8,9,0,10,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step165167 : Forces 14 118 15 [1,3,0,6,12,8,9,13,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165168 : Forces 14 118 15 [1,3,14,6,12,8,9,13,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165169 : Forces 14 118 15 [1,3,0,6,12,8,9,13,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step139914 : Forces 14 118 14 [1,3,0,6,12,8,9,13,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step165167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139915 : Forces 14 118 14 [1,3,0,6,12,8,9,0,10,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step98933 : Forces 14 118 13 [1,3,0,6,12,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step139912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139914⟩, True.intro⟩, True.intro⟩, step139915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98934 : Forces 14 118 13 [1,3,0,6,0,8,9,12,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step98935 : Forces 14 118 13 [1,3,0,6,0,8,9,0,10,11,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57784 : Forces 14 118 12 [1,3,0,6,0,8,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step98931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98932⟩, True.intro⟩, step98933⟩, True.intro⟩, True.intro⟩, step98934⟩, True.intro⟩, True.intro⟩, step98935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98936 : Forces 14 118 13 [1,3,0,6,0,8,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98937 : Forces 14 118 13 [1,3,12,6,0,8,9,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step98938 : Forces 14 118 13 [1,3,0,6,12,8,9,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step139916 : Forces 14 118 14 [1,3,0,6,0,8,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139917 : Forces 14 118 14 [1,3,13,6,0,8,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139918 : Forces 14 118 14 [1,3,0,6,13,8,9,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139919 : Forces 14 118 14 [1,3,0,6,0,8,9,12,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98939 : Forces 14 118 13 [1,3,0,6,0,8,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step139916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139917⟩, True.intro⟩, step139918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139920 : Forces 14 118 14 [1,3,0,6,0,8,9,0,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139921 : Forces 14 118 14 [1,3,13,6,0,8,9,0,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139922 : Forces 14 118 14 [1,3,0,6,13,8,9,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step139923 : Forces 14 118 14 [1,3,0,6,0,8,9,13,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step98940 : Forces 14 118 13 [1,3,0,6,0,8,9,0,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step139920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139921⟩, True.intro⟩, step139922⟩, True.intro⟩, True.intro⟩, step139923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57785 : Forces 14 118 12 [1,3,0,6,0,8,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step98936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98937⟩, True.intro⟩, step98938⟩, True.intro⟩, True.intro⟩, step98939⟩, True.intro⟩, step98940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31501 : Forces 14 118 11 [1,3,0,6,0,8,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57781⟩, True.intro⟩, step57782⟩, True.intro⟩, True.intro⟩, step57783⟩, True.intro⟩, step57784⟩, step57785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57786 : Forces 14 118 12 [1,3,0,6,0,8,9,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57787 : Forces 14 118 12 [1,3,11,6,0,8,9,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step57788 : Forces 14 118 12 [1,3,0,6,11,8,9,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step98941 : Forces 14 118 13 [1,3,0,6,0,8,9,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step98942 : Forces 14 118 13 [1,3,12,6,0,8,9,11,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e3148),(1,p 0x1b2d6a2a525025271e3148)] ?_
  decide +kernel

theorem step98943 : Forces 14 118 13 [1,3,0,6,12,8,9,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139924 : Forces 14 118 14 [1,3,0,6,0,8,9,11,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139925 : Forces 14 118 14 [1,3,13,6,0,8,9,11,12,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step165170 : Forces 14 118 15 [1,3,0,6,13,8,9,11,12,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165171 : Forces 14 118 15 [1,3,14,6,13,8,9,11,12,10,0,5,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step165172 : Forces 14 118 15 [1,3,0,6,13,8,9,11,12,10,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step139926 : Forces 14 118 14 [1,3,0,6,13,8,9,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step165170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139927 : Forces 14 118 14 [1,3,0,6,0,8,9,11,12,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step98944 : Forces 14 118 13 [1,3,0,6,0,8,9,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step139924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139925⟩, True.intro⟩, step139926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98945 : Forces 14 118 13 [1,3,0,6,0,8,9,11,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57789 : Forces 14 118 12 [1,3,0,6,0,8,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98942⟩, True.intro⟩, step98943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98944⟩, True.intro⟩, step98945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98946 : Forces 14 118 13 [1,3,0,6,0,8,9,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98947 : Forces 14 118 13 [1,3,12,6,0,8,9,0,11,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step139928 : Forces 14 118 14 [1,3,0,6,12,8,9,0,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step139929 : Forces 14 118 14 [1,3,13,6,12,8,9,0,11,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step165173 : Forces 14 118 15 [1,3,0,6,12,8,9,13,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165174 : Forces 14 118 15 [1,3,14,6,12,8,9,13,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 9 24 ?_
  decide +kernel

theorem step165175 : Forces 14 118 15 [1,3,0,6,12,8,9,13,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step139930 : Forces 14 118 14 [1,3,0,6,12,8,9,13,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step165173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139931 : Forces 14 118 14 [1,3,0,6,12,8,9,0,11,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step98948 : Forces 14 118 13 [1,3,0,6,12,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step139928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139930⟩, True.intro⟩, True.intro⟩, step139931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98949 : Forces 14 118 13 [1,3,0,6,0,8,9,12,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step98950 : Forces 14 118 13 [1,3,0,6,0,8,9,0,11,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step57790 : Forces 14 118 12 [1,3,0,6,0,8,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step98946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98947⟩, True.intro⟩, step98948⟩, True.intro⟩, True.intro⟩, step98949⟩, True.intro⟩, True.intro⟩, step98950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57791 : Forces 14 118 12 [1,3,0,6,0,8,9,0,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step31502 : Forces 14 118 11 [1,3,0,6,0,8,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step57786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57787⟩, True.intro⟩, step57788⟩, True.intro⟩, True.intro⟩, step57789⟩, step57790⟩, True.intro⟩, step57791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31503 : Forces 14 118 11 [1,3,0,6,0,8,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17267 : Forces 14 118 10 [1,3,0,6,0,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31498⟩, True.intro⟩, step31499⟩, True.intro⟩, True.intro⟩, step31500⟩, step31501⟩, step31502⟩, step31503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31504 : Forces 14 118 11 [1,3,0,6,0,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step31505 : Forces 14 118 11 [1,3,10,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step57792 : Forces 14 118 12 [1,3,0,6,10,8,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step57793 : Forces 14 118 12 [1,3,11,6,10,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step98951 : Forces 14 118 13 [1,3,0,6,10,8,11,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step98952 : Forces 14 118 13 [1,3,12,6,10,8,11,9,0,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step98953 : Forces 14 118 13 [1,3,0,6,10,8,11,9,12,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step139932 : Forces 14 118 14 [1,3,0,6,10,8,11,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step139933 : Forces 14 118 14 [1,3,13,6,10,8,11,9,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step139934 : Forces 14 118 14 [1,3,0,6,10,8,11,9,13,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step139935 : Forces 14 118 14 [1,3,0,6,10,8,11,9,0,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step98954 : Forces 14 118 13 [1,3,0,6,10,8,11,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step139932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139934⟩, True.intro⟩, step139935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98955 : Forces 14 118 13 [1,3,0,6,10,8,11,9,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57794 : Forces 14 118 12 [1,3,0,6,10,8,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98953⟩, step98954⟩, step98955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57795 : Forces 14 118 12 [1,3,0,6,10,8,0,9,11,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step98956 : Forces 14 118 13 [1,3,0,6,10,8,0,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step98957 : Forces 14 118 13 [1,3,12,6,10,8,0,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step98958 : Forces 14 118 13 [1,3,0,6,10,8,12,9,0,11,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0xd9ab51b352814938a4984a4a34618830c2),(625,p 0x6cd5a8d96940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step98959 : Forces 14 118 13 [1,3,0,6,10,8,0,9,12,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step139936 : Forces 14 118 14 [1,3,0,6,10,8,0,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step139937 : Forces 14 118 14 [1,3,13,6,10,8,0,9,0,11,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step139938 : Forces 14 118 14 [1,3,0,6,10,8,13,9,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step139939 : Forces 14 118 14 [1,3,0,6,10,8,0,9,13,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step98960 : Forces 14 118 13 [1,3,0,6,10,8,0,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step139936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139938⟩, True.intro⟩, step139939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57796 : Forces 14 118 12 [1,3,0,6,10,8,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step98956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98958⟩, True.intro⟩, step98959⟩, True.intro⟩, step98960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57797 : Forces 14 118 12 [1,3,0,6,10,8,0,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step31506 : Forces 14 118 11 [1,3,0,6,10,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57794⟩, True.intro⟩, step57795⟩, step57796⟩, step57797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57798 : Forces 14 118 12 [1,3,0,6,0,8,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step57799 : Forces 14 118 12 [1,3,11,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b55325281a2948),(1428,p 0x6d54c94a0314a),(1429,p 0x5d54c94a0314a)] ?_
  decide +kernel

theorem step57800 : Forces 14 118 12 [1,3,0,6,11,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step98961 : Forces 14 118 13 [1,3,0,6,0,8,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step98962 : Forces 14 118 13 [1,3,12,6,0,8,10,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step98963 : Forces 14 118 13 [1,3,0,6,12,8,10,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step139940 : Forces 14 118 14 [1,3,0,6,0,8,10,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139941 : Forces 14 118 14 [1,3,13,6,0,8,10,9,11,12,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step139942 : Forces 14 118 14 [1,3,0,6,13,8,10,9,11,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step139943 : Forces 14 118 14 [1,3,0,6,0,8,10,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step98964 : Forces 14 118 13 [1,3,0,6,0,8,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step139940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139941⟩, True.intro⟩, step139942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98965 : Forces 14 118 13 [1,3,0,6,0,8,10,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57801 : Forces 14 118 12 [1,3,0,6,0,8,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step98961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98962⟩, True.intro⟩, step98963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98964⟩, step98965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98966 : Forces 14 118 13 [1,3,0,6,0,8,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step98967 : Forces 14 118 13 [1,3,12,6,0,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step98968 : Forces 14 118 13 [1,3,0,6,12,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step139944 : Forces 14 118 14 [1,3,0,6,0,8,10,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139945 : Forces 14 118 14 [1,3,13,6,0,8,10,9,12,11,0,5,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step139946 : Forces 14 118 14 [1,3,0,6,13,8,10,9,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139947 : Forces 14 118 14 [1,3,0,6,0,8,10,9,12,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step98969 : Forces 14 118 13 [1,3,0,6,0,8,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step139944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139945⟩, True.intro⟩, step139946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98970 : Forces 14 118 13 [1,3,0,6,0,8,10,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57802 : Forces 14 118 12 [1,3,0,6,0,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step98966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98967⟩, True.intro⟩, step98968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98969⟩, True.intro⟩, step98970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57803 : Forces 14 118 12 [1,3,0,6,0,8,10,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31507 : Forces 14 118 11 [1,3,0,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57799⟩, True.intro⟩, step57800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57801⟩, step57802⟩, step57803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57804 : Forces 14 118 12 [1,3,0,6,0,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step57805 : Forces 14 118 12 [1,3,11,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step57806 : Forces 14 118 12 [1,3,0,6,11,8,0,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step57807 : Forces 14 118 12 [1,3,0,6,0,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step98971 : Forces 14 118 13 [1,3,0,6,0,8,0,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step98972 : Forces 14 118 13 [1,3,12,6,0,8,0,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step98973 : Forces 14 118 13 [1,3,0,6,12,8,0,9,10,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step98974 : Forces 14 118 13 [1,3,0,6,0,8,12,9,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step98975 : Forces 14 118 13 [1,3,0,6,0,8,0,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57808 : Forces 14 118 12 [1,3,0,6,0,8,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step98971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98972⟩, True.intro⟩, step98973⟩, True.intro⟩, step98974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98976 : Forces 14 118 13 [1,3,0,6,0,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98977 : Forces 14 118 13 [1,3,12,6,0,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step98978 : Forces 14 118 13 [1,3,0,6,12,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step139948 : Forces 14 118 14 [1,3,0,6,0,8,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139949 : Forces 14 118 14 [1,3,13,6,0,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139950 : Forces 14 118 14 [1,3,0,6,13,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139951 : Forces 14 118 14 [1,3,0,6,0,8,12,9,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98979 : Forces 14 118 13 [1,3,0,6,0,8,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step139948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139949⟩, True.intro⟩, step139950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139952 : Forces 14 118 14 [1,3,0,6,0,8,0,9,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step139953 : Forces 14 118 14 [1,3,13,6,0,8,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139954 : Forces 14 118 14 [1,3,0,6,13,8,0,9,10,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139955 : Forces 14 118 14 [1,3,0,6,0,8,13,9,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step98980 : Forces 14 118 13 [1,3,0,6,0,8,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step139952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139953⟩, True.intro⟩, step139954⟩, True.intro⟩, step139955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57809 : Forces 14 118 12 [1,3,0,6,0,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step98976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98977⟩, True.intro⟩, step98978⟩, True.intro⟩, step98979⟩, True.intro⟩, True.intro⟩, step98980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31508 : Forces 14 118 11 [1,3,0,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57805⟩, True.intro⟩, step57806⟩, True.intro⟩, step57807⟩, True.intro⟩, True.intro⟩, step57808⟩, step57809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57810 : Forces 14 118 12 [1,3,0,6,0,8,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57811 : Forces 14 118 12 [1,3,11,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step98981 : Forces 14 118 13 [1,3,0,6,11,8,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step98982 : Forces 14 118 13 [1,3,12,6,11,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step139956 : Forces 14 118 14 [1,3,0,6,11,8,12,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step139957 : Forces 14 118 14 [1,3,13,6,11,8,12,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step139958 : Forces 14 118 14 [1,3,0,6,11,8,12,9,13,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step139959 : Forces 14 118 14 [1,3,0,6,11,8,12,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step98983 : Forces 14 118 13 [1,3,0,6,11,8,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step139956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139958⟩, True.intro⟩, step139959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98984 : Forces 14 118 13 [1,3,0,6,11,8,0,9,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step98985 : Forces 14 118 13 [1,3,0,6,11,8,0,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step57812 : Forces 14 118 12 [1,3,0,6,11,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98983⟩, True.intro⟩, step98984⟩, True.intro⟩, step98985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98986 : Forces 14 118 13 [1,3,0,6,0,8,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step98987 : Forces 14 118 13 [1,3,12,6,0,8,11,9,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e3148),(1,p 0x1b2d6a2a525025271e3148)] ?_
  decide +kernel

theorem step98988 : Forces 14 118 13 [1,3,0,6,12,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139960 : Forces 14 118 14 [1,3,0,6,0,8,11,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139961 : Forces 14 118 14 [1,3,13,6,0,8,11,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step139962 : Forces 14 118 14 [1,3,0,6,13,8,11,9,12,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139963 : Forces 14 118 14 [1,3,0,6,0,8,11,9,12,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step98989 : Forces 14 118 13 [1,3,0,6,0,8,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step139960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139961⟩, True.intro⟩, step139962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98990 : Forces 14 118 13 [1,3,0,6,0,8,11,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57813 : Forces 14 118 12 [1,3,0,6,0,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98987⟩, True.intro⟩, step98988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98989⟩, True.intro⟩, step98990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98991 : Forces 14 118 13 [1,3,0,6,0,8,0,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step98992 : Forces 14 118 13 [1,3,12,6,0,8,0,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step98993 : Forces 14 118 13 [1,3,0,6,12,8,0,9,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step98994 : Forces 14 118 13 [1,3,0,6,0,8,12,9,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step139964 : Forces 14 118 14 [1,3,0,6,0,8,0,9,11,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step139965 : Forces 14 118 14 [1,3,13,6,0,8,0,9,11,10,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step139966 : Forces 14 118 14 [1,3,0,6,13,8,0,9,11,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step139967 : Forces 14 118 14 [1,3,0,6,0,8,13,9,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step98995 : Forces 14 118 13 [1,3,0,6,0,8,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step139964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139965⟩, True.intro⟩, step139966⟩, True.intro⟩, step139967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57814 : Forces 14 118 12 [1,3,0,6,0,8,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step98991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98992⟩, True.intro⟩, step98993⟩, True.intro⟩, step98994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98996 : Forces 14 118 13 [1,3,0,6,0,8,0,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step98997 : Forces 14 118 13 [1,3,12,6,0,8,0,9,0,10,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step98998 : Forces 14 118 13 [1,3,0,6,12,8,0,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step98999 : Forces 14 118 13 [1,3,0,6,0,8,12,9,0,10,11,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step99000 : Forces 14 118 13 [1,3,0,6,0,8,0,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step57815 : Forces 14 118 12 [1,3,0,6,0,8,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step98996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98997⟩, True.intro⟩, step98998⟩, True.intro⟩, step98999⟩, True.intro⟩, step99000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31509 : Forces 14 118 11 [1,3,0,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step57810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57811⟩, True.intro⟩, step57812⟩, True.intro⟩, step57813⟩, True.intro⟩, step57814⟩, True.intro⟩, step57815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57816 : Forces 14 118 12 [1,3,0,6,0,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57817 : Forces 14 118 12 [1,3,11,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step57818 : Forces 14 118 12 [1,3,0,6,11,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99001 : Forces 14 118 13 [1,3,0,6,0,8,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99002 : Forces 14 118 13 [1,3,12,6,0,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step99003 : Forces 14 118 13 [1,3,0,6,12,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139968 : Forces 14 118 14 [1,3,0,6,0,8,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139969 : Forces 14 118 14 [1,3,13,6,0,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139970 : Forces 14 118 14 [1,3,0,6,13,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139971 : Forces 14 118 14 [1,3,0,6,0,8,11,9,12,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step99004 : Forces 14 118 13 [1,3,0,6,0,8,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step139968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139969⟩, True.intro⟩, step139970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139972 : Forces 14 118 14 [1,3,0,6,0,8,11,9,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step139973 : Forces 14 118 14 [1,3,13,6,0,8,11,9,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139974 : Forces 14 118 14 [1,3,0,6,13,8,11,9,0,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step139975 : Forces 14 118 14 [1,3,0,6,0,8,11,9,13,12,10,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99005 : Forces 14 118 13 [1,3,0,6,0,8,11,9,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step139972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139973⟩, True.intro⟩, step139974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57819 : Forces 14 118 12 [1,3,0,6,0,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step99001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99002⟩, True.intro⟩, step99003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99004⟩, step99005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99006 : Forces 14 118 13 [1,3,0,6,0,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99007 : Forces 14 118 13 [1,3,12,6,0,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step99008 : Forces 14 118 13 [1,3,0,6,12,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99009 : Forces 14 118 13 [1,3,0,6,0,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step139976 : Forces 14 118 14 [1,3,0,6,0,8,0,9,11,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step139977 : Forces 14 118 14 [1,3,13,6,0,8,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139978 : Forces 14 118 14 [1,3,0,6,13,8,0,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step139979 : Forces 14 118 14 [1,3,0,6,0,8,13,9,11,12,10,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99010 : Forces 14 118 13 [1,3,0,6,0,8,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step139976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139977⟩, True.intro⟩, step139978⟩, True.intro⟩, step139979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57820 : Forces 14 118 12 [1,3,0,6,0,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step99006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99007⟩, True.intro⟩, step99008⟩, True.intro⟩, step99009⟩, True.intro⟩, True.intro⟩, step99010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99011 : Forces 14 118 13 [1,3,0,6,0,8,0,9,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99012 : Forces 14 118 13 [1,3,12,6,0,8,0,9,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step99013 : Forces 14 118 13 [1,3,0,6,12,8,0,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step99014 : Forces 14 118 13 [1,3,0,6,0,8,12,9,0,11,10,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step99015 : Forces 14 118 13 [1,3,0,6,0,8,0,9,12,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step57821 : Forces 14 118 12 [1,3,0,6,0,8,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step99011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99012⟩, True.intro⟩, step99013⟩, True.intro⟩, step99014⟩, True.intro⟩, step99015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31510 : Forces 14 118 11 [1,3,0,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step57816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57817⟩, True.intro⟩, step57818⟩, True.intro⟩, step57819⟩, True.intro⟩, step57820⟩, step57821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17268 : Forces 14 118 10 [1,3,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31505⟩, True.intro⟩, step31506⟩, True.intro⟩, step31507⟩, True.intro⟩, step31508⟩, step31509⟩, step31510⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
