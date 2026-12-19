import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39770 : Forces 14 118 11 [1,6,9,0,0,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a278c41852082902),(2,p 0xdb6a94940949c89e68841842082102),(2,p 0x6d54c94a079a2108)] ?_
  decide +kernel

theorem step39771 : Forces 14 118 11 [1,6,9,10,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step76167 : Forces 14 118 12 [1,6,9,0,10,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step76168 : Forces 14 118 12 [1,6,9,11,10,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step76169 : Forces 14 118 12 [1,6,9,0,10,11,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x1b6d5292814938949868a41842082102),(477,p 0xdb6a94940949c68841842082102),(476,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step76170 : Forces 14 118 12 [1,6,9,0,10,0,8,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76171 : Forces 14 118 12 [1,6,9,0,10,0,8,4,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step76172 : Forces 14 118 12 [1,6,9,0,10,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39772 : Forces 14 118 11 [1,6,9,0,10,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76168⟩, True.intro⟩, step76169⟩, True.intro⟩, True.intro⟩, step76170⟩, step76171⟩, step76172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39773 : Forces 14 118 11 [1,6,9,0,0,10,8,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step39774 : Forces 14 118 11 [1,6,9,0,0,0,8,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d529491e5922106),(3334,p 0xa5286962108)] ?_
  decide +kernel

theorem step39775 : Forces 14 118 11 [1,6,9,0,0,0,8,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step39776 : Forces 14 118 11 [1,6,9,0,0,0,8,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21327 : Forces 14 118 10 [1,6,9,0,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39771⟩, step39772⟩, step39773⟩, True.intro⟩, True.intro⟩, step39774⟩, step39775⟩, step39776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39777 : Forces 14 118 11 [1,6,0,9,0,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step39778 : Forces 14 118 11 [1,6,10,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step76173 : Forces 14 118 12 [1,6,0,9,10,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step76174 : Forces 14 118 12 [1,6,11,9,10,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step76175 : Forces 14 118 12 [1,6,0,9,10,11,8,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step156240 : Forces 14 118 14 [1,6,0,9,10,0,8,4,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156241 : Forces 14 118 14 [1,6,13,9,10,0,8,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step156242 : Forces 14 118 14 [1,6,0,9,10,13,8,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step171564 : Forces 14 118 15 [1,6,0,9,10,0,8,4,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171565 : Forces 14 118 15 [1,6,14,9,10,0,8,4,11,13,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step171566 : Forces 14 118 15 [1,6,0,9,10,14,8,4,11,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step171567 : Forces 14 118 15 [1,6,0,9,10,0,8,4,11,13,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156243 : Forces 14 118 14 [1,6,0,9,10,0,8,4,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step171564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171565⟩, True.intro⟩, True.intro⟩, step171566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156244 : Forces 14 118 14 [1,6,0,9,10,0,8,4,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step124086 : Forces 14 118 13 [1,6,0,9,10,0,8,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step156240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156241⟩, True.intro⟩, True.intro⟩, step156242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156243⟩, step156244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76176 : Forces 14 118 12 [1,6,0,9,10,0,8,4,11,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124086
  decide +kernel

theorem step156245 : Forces 14 118 14 [1,6,0,9,10,0,8,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156246 : Forces 14 118 14 [1,6,13,9,10,0,8,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step171568 : Forces 14 118 15 [1,6,0,9,10,13,8,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171569 : Forces 14 118 15 [1,6,14,9,10,13,8,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171570 : Forces 14 118 15 [1,6,0,9,10,13,8,4,14,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step171571 : Forces 14 118 15 [1,6,0,9,10,13,8,4,0,11,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156247 : Forces 14 118 14 [1,6,0,9,10,13,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step171568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171570⟩, True.intro⟩, step171571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171572 : Forces 14 118 15 [1,6,0,9,10,0,8,4,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step179739 : Forces 14 118 16 [1,6,14,9,10,0,8,4,13,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step179740 : Forces 14 118 16 [1,6,14,9,10,15,8,4,13,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step179741 : Forces 14 118 16 [1,6,14,9,10,0,8,4,13,11,15,3,2] [] Required := by
  refine collision 1 3 10 13 20 ?_
  decide +kernel

theorem step171573 : Forces 14 118 15 [1,6,14,9,10,0,8,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step179739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171574 : Forces 14 118 15 [1,6,0,9,10,14,8,4,13,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step171575 : Forces 14 118 15 [1,6,0,9,10,0,8,4,13,11,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156248 : Forces 14 118 14 [1,6,0,9,10,0,8,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step171572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171573⟩, True.intro⟩, True.intro⟩, step171574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171576 : Forces 14 118 15 [1,6,0,9,10,0,8,4,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171577 : Forces 14 118 15 [1,6,14,9,10,0,8,4,0,11,13,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step171578 : Forces 14 118 15 [1,6,0,9,10,14,8,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step171579 : Forces 14 118 15 [1,6,0,9,10,0,8,4,14,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156249 : Forces 14 118 14 [1,6,0,9,10,0,8,4,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171577⟩, True.intro⟩, True.intro⟩, step171578⟩, True.intro⟩, True.intro⟩, step171579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124087 : Forces 14 118 13 [1,6,0,9,10,0,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156246⟩, True.intro⟩, True.intro⟩, step156247⟩, True.intro⟩, True.intro⟩, step156248⟩, True.intro⟩, step156249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76177 : Forces 14 118 12 [1,6,0,9,10,0,8,4,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124087
  decide +kernel

theorem step156250 : Forces 14 118 14 [1,6,0,9,10,0,8,4,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156251 : Forces 14 118 14 [1,6,13,9,10,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step179742 : Forces 14 118 16 [1,6,0,9,10,13,8,4,0,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179743 : Forces 14 118 16 [1,6,15,9,10,13,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step179744 : Forces 14 118 16 [1,6,0,9,10,13,8,4,15,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179745 : Forces 14 118 16 [1,6,0,9,10,13,8,4,0,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171580 : Forces 14 118 15 [1,6,0,9,10,13,8,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step179742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179744⟩, step179745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156252 : Forces 14 118 14 [1,6,0,9,10,13,8,4,0,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171580
  decide +kernel

theorem step156253 : Forces 14 118 14 [1,6,0,9,10,0,8,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step179746 : Forces 14 118 16 [1,6,0,9,10,0,8,4,0,13,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179747 : Forces 14 118 16 [1,6,15,9,10,0,8,4,0,13,11,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step179748 : Forces 14 118 16 [1,6,0,9,10,15,8,4,0,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step179749 : Forces 14 118 16 [1,6,0,9,10,0,8,4,15,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171581 : Forces 14 118 15 [1,6,0,9,10,0,8,4,0,13,11,3,2] [] Required := by
  refine splitGap ?_ step179746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179747⟩, True.intro⟩, True.intro⟩, step179748⟩, True.intro⟩, True.intro⟩, step179749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156254 : Forces 14 118 14 [1,6,0,9,10,0,8,4,0,13,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171581
  decide +kernel

theorem step124088 : Forces 14 118 13 [1,6,0,9,10,0,8,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step156250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156251⟩, True.intro⟩, True.intro⟩, step156252⟩, True.intro⟩, True.intro⟩, step156253⟩, step156254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76178 : Forces 14 118 12 [1,6,0,9,10,0,8,4,0,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step124088
  decide +kernel

theorem step39779 : Forces 14 118 11 [1,6,0,9,10,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76174⟩, True.intro⟩, True.intro⟩, step76175⟩, True.intro⟩, True.intro⟩, step76176⟩, step76177⟩, step76178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39780 : Forces 14 118 11 [1,6,0,9,0,10,8,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step76179 : Forces 14 118 12 [1,6,0,9,0,0,8,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step76180 : Forces 14 118 12 [1,6,11,9,0,0,8,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1250,p 0xdb25292294814a3913c52902946),(833,p 0x1b54a52489a2948),(417,p 0x6d529491a294a)] ?_
  decide +kernel

theorem step156255 : Forces 14 118 14 [1,6,0,9,11,0,8,4,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156256 : Forces 14 118 14 [1,6,13,9,11,0,8,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step179750 : Forces 14 118 16 [1,6,0,9,11,13,8,4,10,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step179751 : Forces 14 118 16 [1,6,15,9,11,13,8,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step179752 : Forces 14 118 16 [1,6,0,9,11,13,8,4,10,15,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step179753 : Forces 14 118 16 [1,6,0,9,11,13,8,4,10,0,15,3,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step171582 : Forces 14 118 15 [1,6,0,9,11,13,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step179750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179752⟩, step179753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156257 : Forces 14 118 14 [1,6,0,9,11,13,8,4,10,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step171582
  decide +kernel

theorem step156258 : Forces 14 118 14 [1,6,0,9,11,0,8,4,10,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156259 : Forces 14 118 14 [1,6,0,9,11,0,8,4,10,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step124089 : Forces 14 118 13 [1,6,0,9,11,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step156255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156256⟩, True.intro⟩, True.intro⟩, step156257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156258⟩, step156259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76181 : Forces 14 118 12 [1,6,0,9,11,0,8,4,10,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124089
  decide +kernel

theorem step76182 : Forces 14 118 12 [1,6,0,9,0,11,8,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step76183 : Forces 14 118 12 [1,6,0,9,0,0,8,4,10,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76184 : Forces 14 118 12 [1,6,0,9,0,0,8,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39781 : Forces 14 118 11 [1,6,0,9,0,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76180⟩, True.intro⟩, step76181⟩, step76182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76183⟩, step76184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76185 : Forces 14 118 12 [1,6,0,9,0,0,8,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step76186 : Forces 14 118 12 [1,6,11,9,0,0,8,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step156260 : Forces 14 118 14 [1,6,0,9,11,0,8,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156261 : Forces 14 118 14 [1,6,13,9,11,0,8,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step171583 : Forces 14 118 15 [1,6,0,9,11,13,8,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171584 : Forces 14 118 15 [1,6,14,9,11,13,8,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171585 : Forces 14 118 15 [1,6,0,9,11,13,8,4,14,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step171586 : Forces 14 118 15 [1,6,0,9,11,13,8,4,0,10,14,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step156262 : Forces 14 118 14 [1,6,0,9,11,13,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171585⟩, True.intro⟩, step171586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171587 : Forces 14 118 15 [1,6,0,9,11,0,8,4,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171588 : Forces 14 118 15 [1,6,14,9,11,0,8,4,13,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step171589 : Forces 14 118 15 [1,6,0,9,11,14,8,4,13,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step171590 : Forces 14 118 15 [1,6,0,9,11,0,8,4,13,10,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step156263 : Forces 14 118 14 [1,6,0,9,11,0,8,4,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step171587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171588⟩, True.intro⟩, True.intro⟩, step171589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171591 : Forces 14 118 15 [1,6,0,9,11,0,8,4,0,10,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171592 : Forces 14 118 15 [1,6,14,9,11,0,8,4,0,10,13,3,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step171593 : Forces 14 118 15 [1,6,0,9,11,14,8,4,0,10,13,3,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step171594 : Forces 14 118 15 [1,6,0,9,11,0,8,4,14,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156264 : Forces 14 118 14 [1,6,0,9,11,0,8,4,0,10,13,3,2] [] Required := by
  refine splitGap ?_ step171591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171592⟩, True.intro⟩, True.intro⟩, step171593⟩, True.intro⟩, True.intro⟩, step171594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124090 : Forces 14 118 13 [1,6,0,9,11,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156261⟩, True.intro⟩, True.intro⟩, step156262⟩, True.intro⟩, True.intro⟩, step156263⟩, True.intro⟩, step156264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76187 : Forces 14 118 12 [1,6,0,9,11,0,8,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124090
  decide +kernel

theorem step156265 : Forces 14 118 14 [1,6,0,9,0,11,8,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step156266 : Forces 14 118 14 [1,6,13,9,0,11,8,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step171595 : Forces 14 118 15 [1,6,0,9,13,11,8,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171596 : Forces 14 118 15 [1,6,14,9,13,11,8,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step171597 : Forces 14 118 15 [1,6,0,9,13,11,8,4,14,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step171598 : Forces 14 118 15 [1,6,0,9,13,11,8,4,0,10,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step156267 : Forces 14 118 14 [1,6,0,9,13,11,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171597⟩, True.intro⟩, step171598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156268 : Forces 14 118 14 [1,6,0,9,0,11,8,4,13,10,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step156269 : Forces 14 118 14 [1,6,0,9,0,11,8,4,0,10,13,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step124091 : Forces 14 118 13 [1,6,0,9,0,11,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156266⟩, True.intro⟩, step156267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156268⟩, True.intro⟩, step156269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76188 : Forces 14 118 12 [1,6,0,9,0,11,8,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124091
  decide +kernel

theorem step76189 : Forces 14 118 12 [1,6,0,9,0,0,8,4,11,10,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76190 : Forces 14 118 12 [1,6,0,9,0,0,8,4,0,10,11,3,2] [] Required := by
  refine priced 10000 [(303,p 0xd9a940a49c9a241482c518828c2),(1061,p 0xa94940949c89e314824418820c2),(151,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step39782 : Forces 14 118 11 [1,6,0,9,0,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76186⟩, True.intro⟩, step76187⟩, step76188⟩, True.intro⟩, True.intro⟩, step76189⟩, True.intro⟩, step76190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39783 : Forces 14 118 11 [1,6,0,9,0,0,8,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step21328 : Forces 14 118 10 [1,6,0,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39778⟩, True.intro⟩, step39779⟩, step39780⟩, True.intro⟩, True.intro⟩, step39781⟩, step39782⟩, step39783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39784 : Forces 14 118 11 [1,6,0,0,9,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step76191 : Forces 14 118 12 [1,6,10,0,9,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step76192 : Forces 14 118 12 [1,6,10,11,9,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step76193 : Forces 14 118 12 [1,6,10,0,9,11,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x1b6d5292814938949868a41842082102),(477,p 0xdb6a94940949c68841842082102),(476,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step76194 : Forces 14 118 12 [1,6,10,0,9,0,8,4,11,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step156270 : Forces 14 118 14 [1,6,10,0,9,0,8,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step156271 : Forces 14 118 14 [1,6,10,13,9,0,8,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e4483143188),(834,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step171599 : Forces 14 118 15 [1,6,10,0,9,13,8,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171600 : Forces 14 118 15 [1,6,10,14,9,13,8,4,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step171601 : Forces 14 118 15 [1,6,10,0,9,13,8,4,14,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step171602 : Forces 14 118 15 [1,6,10,0,9,13,8,4,0,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156272 : Forces 14 118 14 [1,6,10,0,9,13,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step171599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171601⟩, True.intro⟩, step171602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156273 : Forces 14 118 14 [1,6,10,0,9,0,8,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step156274 : Forces 14 118 14 [1,6,10,0,9,0,8,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124092 : Forces 14 118 13 [1,6,10,0,9,0,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156271⟩, True.intro⟩, step156272⟩, True.intro⟩, True.intro⟩, step156273⟩, True.intro⟩, step156274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76195 : Forces 14 118 12 [1,6,10,0,9,0,8,4,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124092
  decide +kernel

theorem step76196 : Forces 14 118 12 [1,6,10,0,9,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39785 : Forces 14 118 11 [1,6,10,0,9,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76192⟩, True.intro⟩, step76193⟩, True.intro⟩, True.intro⟩, step76194⟩, step76195⟩, step76196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76197 : Forces 14 118 12 [1,6,0,10,9,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step76198 : Forces 14 118 12 [1,6,11,10,9,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step76199 : Forces 14 118 12 [1,6,0,10,9,11,8,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step156275 : Forces 14 118 14 [1,6,0,10,9,0,8,4,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156276 : Forces 14 118 14 [1,6,13,10,9,0,8,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step156277 : Forces 14 118 14 [1,6,0,10,9,13,8,4,11,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step171603 : Forces 14 118 15 [1,6,0,10,9,0,8,4,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171604 : Forces 14 118 15 [1,6,14,10,9,0,8,4,11,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step171605 : Forces 14 118 15 [1,6,0,10,9,14,8,4,11,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step171606 : Forces 14 118 15 [1,6,0,10,9,0,8,4,11,13,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156278 : Forces 14 118 14 [1,6,0,10,9,0,8,4,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step171603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171604⟩, True.intro⟩, True.intro⟩, step171605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156279 : Forces 14 118 14 [1,6,0,10,9,0,8,4,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step124093 : Forces 14 118 13 [1,6,0,10,9,0,8,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step156275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156276⟩, True.intro⟩, True.intro⟩, step156277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156278⟩, step156279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76200 : Forces 14 118 12 [1,6,0,10,9,0,8,4,11,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124093
  decide +kernel

theorem step156280 : Forces 14 118 14 [1,6,0,10,9,0,8,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156281 : Forces 14 118 14 [1,6,13,10,9,0,8,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step171607 : Forces 14 118 15 [1,6,0,10,9,13,8,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171608 : Forces 14 118 15 [1,6,14,10,9,13,8,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171609 : Forces 14 118 15 [1,6,0,10,9,13,8,4,14,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step171610 : Forces 14 118 15 [1,6,0,10,9,13,8,4,0,11,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156282 : Forces 14 118 14 [1,6,0,10,9,13,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step171607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171609⟩, True.intro⟩, step171610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171611 : Forces 14 118 15 [1,6,0,10,9,0,8,4,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171612 : Forces 14 118 15 [1,6,14,10,9,0,8,4,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step171613 : Forces 14 118 15 [1,6,0,10,9,14,8,4,13,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step171614 : Forces 14 118 15 [1,6,0,10,9,0,8,4,13,11,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156283 : Forces 14 118 14 [1,6,0,10,9,0,8,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step171611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171612⟩, True.intro⟩, True.intro⟩, step171613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171615 : Forces 14 118 15 [1,6,0,10,9,0,8,4,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171616 : Forces 14 118 15 [1,6,14,10,9,0,8,4,0,11,13,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step179754 : Forces 14 118 16 [1,6,0,10,9,14,8,4,0,11,13,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step179755 : Forces 14 118 16 [1,6,15,10,9,14,8,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step179756 : Forces 14 118 16 [1,6,0,10,9,14,8,4,15,11,13,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171617 : Forces 14 118 15 [1,6,0,10,9,14,8,4,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step179754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171618 : Forces 14 118 15 [1,6,0,10,9,0,8,4,14,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156284 : Forces 14 118 14 [1,6,0,10,9,0,8,4,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171616⟩, True.intro⟩, True.intro⟩, step171617⟩, True.intro⟩, True.intro⟩, step171618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124094 : Forces 14 118 13 [1,6,0,10,9,0,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156281⟩, True.intro⟩, True.intro⟩, step156282⟩, True.intro⟩, True.intro⟩, step156283⟩, True.intro⟩, step156284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76201 : Forces 14 118 12 [1,6,0,10,9,0,8,4,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124094
  decide +kernel

theorem step156285 : Forces 14 118 14 [1,6,0,10,9,0,8,4,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156286 : Forces 14 118 14 [1,6,13,10,9,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step179757 : Forces 14 118 16 [1,6,0,10,9,13,8,4,0,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179758 : Forces 14 118 16 [1,6,15,10,9,13,8,4,0,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step179759 : Forces 14 118 16 [1,6,0,10,9,13,8,4,15,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step186171 : Forces 14 118 18 [1,6,0,10,9,13,8,4,0,15,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step186172 : Forces 14 118 18 [1,6,17,10,9,13,8,4,0,15,11,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step186173 : Forces 14 118 18 [1,6,0,10,9,13,8,4,17,15,11,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step184314 : Forces 14 118 17 [1,6,0,10,9,13,8,4,0,15,11,3,2] [] Required := by
  refine splitGap ?_ step186171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179760 : Forces 14 118 16 [1,6,0,10,9,13,8,4,0,15,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184314
  decide +kernel

theorem step171619 : Forces 14 118 15 [1,6,0,10,9,13,8,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step179757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179759⟩, step179760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156287 : Forces 14 118 14 [1,6,0,10,9,13,8,4,0,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171619
  decide +kernel

theorem step156288 : Forces 14 118 14 [1,6,0,10,9,0,8,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step179761 : Forces 14 118 16 [1,6,0,10,9,0,8,4,0,13,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step186174 : Forces 14 118 18 [1,6,15,10,9,0,8,4,0,13,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c99062873103186),(2,p 0x54a4a04a4e4473143188),(2,p 0x1325281e318a)] ?_
  decide +kernel

theorem step186175 : Forces 14 118 18 [1,6,15,10,9,17,8,4,0,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step186176 : Forces 14 118 18 [1,6,15,10,9,0,8,4,17,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step184315 : Forces 14 118 17 [1,6,15,10,9,0,8,4,0,13,11,3,2] [] Required := by
  refine splitGap ?_ step186174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186175⟩, True.intro⟩, True.intro⟩, step186176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179762 : Forces 14 118 16 [1,6,15,10,9,0,8,4,0,13,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184315
  decide +kernel

theorem step179763 : Forces 14 118 16 [1,6,0,10,9,15,8,4,0,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step179764 : Forces 14 118 16 [1,6,0,10,9,0,8,4,15,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171620 : Forces 14 118 15 [1,6,0,10,9,0,8,4,0,13,11,3,2] [] Required := by
  refine splitGap ?_ step179761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179762⟩, True.intro⟩, True.intro⟩, step179763⟩, True.intro⟩, True.intro⟩, step179764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156289 : Forces 14 118 14 [1,6,0,10,9,0,8,4,0,13,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171620
  decide +kernel

theorem step124095 : Forces 14 118 13 [1,6,0,10,9,0,8,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step156285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156286⟩, True.intro⟩, True.intro⟩, step156287⟩, True.intro⟩, True.intro⟩, step156288⟩, step156289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76202 : Forces 14 118 12 [1,6,0,10,9,0,8,4,0,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step124095
  decide +kernel

theorem step39786 : Forces 14 118 11 [1,6,0,10,9,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76198⟩, True.intro⟩, True.intro⟩, step76199⟩, True.intro⟩, True.intro⟩, step76200⟩, step76201⟩, step76202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39787 : Forces 14 118 11 [1,6,0,0,9,10,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step76203 : Forces 14 118 12 [1,6,0,0,9,0,8,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step156290 : Forces 14 118 14 [1,6,11,0,9,0,8,4,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step156291 : Forces 14 118 14 [1,6,11,13,9,0,8,4,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step156292 : Forces 14 118 14 [1,6,11,0,9,13,8,4,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step179765 : Forces 14 118 16 [1,6,11,0,9,0,8,4,10,13,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step179766 : Forces 14 118 16 [1,6,11,15,9,0,8,4,10,13,0,3,2] [] Required := by
  refine collision 2 5 6 10 35 ?_
  decide +kernel

theorem step179767 : Forces 14 118 16 [1,6,11,0,9,15,8,4,10,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step179768 : Forces 14 118 16 [1,6,11,0,9,0,8,4,10,13,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step171621 : Forces 14 118 15 [1,6,11,0,9,0,8,4,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step179765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179766⟩, True.intro⟩, step179767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156293 : Forces 14 118 14 [1,6,11,0,9,0,8,4,10,13,0,3,2] [] Required := by
  refine advance 7 9 ?_ step171621
  decide +kernel

theorem step156294 : Forces 14 118 14 [1,6,11,0,9,0,8,4,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124096 : Forces 14 118 13 [1,6,11,0,9,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step156290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156291⟩, True.intro⟩, step156292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156293⟩, step156294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76204 : Forces 14 118 12 [1,6,11,0,9,0,8,4,10,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124096
  decide +kernel

theorem step156295 : Forces 14 118 14 [1,6,0,11,9,0,8,4,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156296 : Forces 14 118 14 [1,6,13,11,9,0,8,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step156297 : Forces 14 118 14 [1,6,0,11,9,13,8,4,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step156298 : Forces 14 118 14 [1,6,0,11,9,0,8,4,10,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156299 : Forces 14 118 14 [1,6,0,11,9,0,8,4,10,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step124097 : Forces 14 118 13 [1,6,0,11,9,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step156295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156296⟩, True.intro⟩, True.intro⟩, step156297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156298⟩, step156299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76205 : Forces 14 118 12 [1,6,0,11,9,0,8,4,10,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124097
  decide +kernel

theorem step76206 : Forces 14 118 12 [1,6,0,0,9,11,8,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76207 : Forces 14 118 12 [1,6,0,0,9,0,8,4,10,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76208 : Forces 14 118 12 [1,6,0,0,9,0,8,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39788 : Forces 14 118 11 [1,6,0,0,9,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76204⟩, step76205⟩, True.intro⟩, step76206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76207⟩, step76208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76209 : Forces 14 118 12 [1,6,0,0,9,0,8,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step156300 : Forces 14 118 14 [1,6,11,0,9,0,8,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step156301 : Forces 14 118 14 [1,6,11,13,9,0,8,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e4483143188),(834,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step171622 : Forces 14 118 15 [1,6,11,0,9,13,8,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step171623 : Forces 14 118 15 [1,6,11,14,9,13,8,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step171624 : Forces 14 118 15 [1,6,11,0,9,13,8,4,14,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step171625 : Forces 14 118 15 [1,6,11,0,9,13,8,4,0,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156302 : Forces 14 118 14 [1,6,11,0,9,13,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171624⟩, True.intro⟩, step171625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156303 : Forces 14 118 14 [1,6,11,0,9,0,8,4,13,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156304 : Forces 14 118 14 [1,6,11,0,9,0,8,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124098 : Forces 14 118 13 [1,6,11,0,9,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156301⟩, True.intro⟩, step156302⟩, True.intro⟩, True.intro⟩, step156303⟩, True.intro⟩, step156304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76210 : Forces 14 118 12 [1,6,11,0,9,0,8,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124098
  decide +kernel

theorem step156305 : Forces 14 118 14 [1,6,0,11,9,0,8,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156306 : Forces 14 118 14 [1,6,13,11,9,0,8,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step171626 : Forces 14 118 15 [1,6,0,11,9,13,8,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171627 : Forces 14 118 15 [1,6,14,11,9,13,8,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step171628 : Forces 14 118 15 [1,6,0,11,9,13,8,4,14,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step179769 : Forces 14 118 16 [1,6,0,11,9,13,8,4,0,10,14,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step179770 : Forces 14 118 16 [1,6,15,11,9,13,8,4,0,10,14,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step179771 : Forces 14 118 16 [1,6,0,11,9,13,8,4,15,10,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step171629 : Forces 14 118 15 [1,6,0,11,9,13,8,4,0,10,14,3,2] [] Required := by
  refine splitGap ?_ step179769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156307 : Forces 14 118 14 [1,6,0,11,9,13,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171628⟩, True.intro⟩, step171629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171630 : Forces 14 118 15 [1,6,0,11,9,0,8,4,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171631 : Forces 14 118 15 [1,6,14,11,9,0,8,4,13,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step171632 : Forces 14 118 15 [1,6,0,11,9,14,8,4,13,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step171633 : Forces 14 118 15 [1,6,0,11,9,0,8,4,13,10,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step156308 : Forces 14 118 14 [1,6,0,11,9,0,8,4,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step171630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171631⟩, True.intro⟩, True.intro⟩, step171632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171634 : Forces 14 118 15 [1,6,0,11,9,0,8,4,0,10,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171635 : Forces 14 118 15 [1,6,14,11,9,0,8,4,0,10,13,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step171636 : Forces 14 118 15 [1,6,0,11,9,14,8,4,0,10,13,3,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step171637 : Forces 14 118 15 [1,6,0,11,9,0,8,4,14,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156309 : Forces 14 118 14 [1,6,0,11,9,0,8,4,0,10,13,3,2] [] Required := by
  refine splitGap ?_ step171634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171635⟩, True.intro⟩, True.intro⟩, step171636⟩, True.intro⟩, True.intro⟩, step171637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124099 : Forces 14 118 13 [1,6,0,11,9,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156306⟩, True.intro⟩, True.intro⟩, step156307⟩, True.intro⟩, True.intro⟩, step156308⟩, True.intro⟩, step156309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76211 : Forces 14 118 12 [1,6,0,11,9,0,8,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124099
  decide +kernel

theorem step76212 : Forces 14 118 12 [1,6,0,0,9,11,8,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(90,p 0x366ad46cd4a06a4e29261492913c618830c2),(541,p 0x1b356a2a5250292712930d2c418820c2),(720,p 0xd9ab515292812938d24418820c2),(181,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step76213 : Forces 14 118 12 [1,6,0,0,9,0,8,4,11,10,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76214 : Forces 14 118 12 [1,6,0,0,9,0,8,4,0,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c88c628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step39789 : Forces 14 118 11 [1,6,0,0,9,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76210⟩, step76211⟩, True.intro⟩, step76212⟩, True.intro⟩, True.intro⟩, step76213⟩, True.intro⟩, step76214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39790 : Forces 14 118 11 [1,6,0,0,9,0,8,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step21329 : Forces 14 118 10 [1,6,0,0,9,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39785⟩, step39786⟩, True.intro⟩, step39787⟩, True.intro⟩, True.intro⟩, step39788⟩, step39789⟩, step39790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21330 : Forces 14 118 10 [1,6,0,0,0,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

end Pure14L118
