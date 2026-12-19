import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42995 : Forces 13 101 9 [1,0,0,7,0,0,4,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step151887 : Forces 13 101 11 [1,8,0,7,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step232149 : Forces 13 101 12 [1,8,10,7,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step232150 : Forces 13 101 12 [1,8,10,7,11,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step326784 : Forces 13 101 13 [1,8,10,7,0,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326785 : Forces 13 101 13 [1,8,10,7,12,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step326786 : Forces 13 101 13 [1,8,10,7,0,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326787 : Forces 13 101 13 [1,8,10,7,0,11,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232151 : Forces 13 101 12 [1,8,10,7,0,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326785⟩, True.intro⟩, True.intro⟩, step326786⟩, True.intro⟩, step326787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232152 : Forces 13 101 12 [1,8,10,7,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step232153 : Forces 13 101 12 [1,8,10,7,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step151888 : Forces 13 101 11 [1,8,10,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232150⟩, step232151⟩, True.intro⟩, step232152⟩, True.intro⟩, step232153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232154 : Forces 13 101 12 [1,8,0,7,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326788 : Forces 13 101 13 [1,8,11,7,10,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326789 : Forces 13 101 13 [1,8,11,7,10,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step326790 : Forces 13 101 13 [1,8,11,7,10,0,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326791 : Forces 13 101 13 [1,8,11,7,10,0,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232155 : Forces 13 101 12 [1,8,11,7,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326789⟩, True.intro⟩, step326790⟩, True.intro⟩, step326791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326792 : Forces 13 101 13 [1,8,0,7,10,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326793 : Forces 13 101 13 [1,8,12,7,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step392970 : Forces 13 101 14 [1,8,0,7,10,11,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392971 : Forces 13 101 14 [1,8,13,7,10,11,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step392972 : Forces 13 101 14 [1,8,0,7,10,11,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326794 : Forces 13 101 13 [1,8,0,7,10,11,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step392970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326795 : Forces 13 101 13 [1,8,0,7,10,11,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232156 : Forces 13 101 12 [1,8,0,7,10,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326794⟩, True.intro⟩, step326795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232157 : Forces 13 101 12 [1,8,0,7,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step232158 : Forces 13 101 12 [1,8,0,7,10,0,4,0,6,11,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step151889 : Forces 13 101 11 [1,8,0,7,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232155⟩, True.intro⟩, True.intro⟩, step232156⟩, True.intro⟩, step232157⟩, True.intro⟩, step232158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232159 : Forces 13 101 12 [1,8,0,7,0,10,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step326796 : Forces 13 101 13 [1,8,11,7,0,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step326797 : Forces 13 101 13 [1,8,11,7,12,10,4,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step326798 : Forces 13 101 13 [1,8,11,7,0,10,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326799 : Forces 13 101 13 [1,8,11,7,0,10,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step232160 : Forces 13 101 12 [1,8,11,7,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326797⟩, True.intro⟩, True.intro⟩, step326798⟩, True.intro⟩, step326799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326800 : Forces 13 101 13 [1,8,0,7,11,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326801 : Forces 13 101 13 [1,8,12,7,11,10,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step326802 : Forces 13 101 13 [1,8,0,7,11,10,4,12,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step326803 : Forces 13 101 13 [1,8,0,7,11,10,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step232161 : Forces 13 101 12 [1,8,0,7,11,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326802⟩, True.intro⟩, step326803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326804 : Forces 13 101 13 [1,8,0,7,0,10,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326805 : Forces 13 101 13 [1,8,12,7,0,10,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step392973 : Forces 13 101 14 [1,8,0,7,12,10,4,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392974 : Forces 13 101 14 [1,8,13,7,12,10,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step392975 : Forces 13 101 14 [1,8,0,7,12,10,4,11,6,13,3,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step326806 : Forces 13 101 13 [1,8,0,7,12,10,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step392973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326807 : Forces 13 101 13 [1,8,0,7,0,10,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232162 : Forces 13 101 12 [1,8,0,7,0,10,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326805⟩, True.intro⟩, step326806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232163 : Forces 13 101 12 [1,8,0,7,0,10,4,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151890 : Forces 13 101 11 [1,8,0,7,0,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232160⟩, True.intro⟩, step232161⟩, True.intro⟩, True.intro⟩, step232162⟩, True.intro⟩, step232163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232164 : Forces 13 101 12 [1,8,0,7,0,0,4,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step232165 : Forces 13 101 12 [1,8,11,7,0,0,4,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step326808 : Forces 13 101 13 [1,8,0,7,11,0,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326809 : Forces 13 101 13 [1,8,12,7,11,0,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step326810 : Forces 13 101 13 [1,8,0,7,11,12,4,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step326811 : Forces 13 101 13 [1,8,0,7,11,0,4,10,6,12,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step232166 : Forces 13 101 12 [1,8,0,7,11,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326809⟩, True.intro⟩, True.intro⟩, step326810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326812 : Forces 13 101 13 [1,8,0,7,0,11,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step326813 : Forces 13 101 13 [1,8,12,7,0,11,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step392976 : Forces 13 101 14 [1,8,0,7,12,11,4,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392977 : Forces 13 101 14 [1,8,13,7,12,11,4,10,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step392978 : Forces 13 101 14 [1,8,0,7,12,11,4,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step326814 : Forces 13 101 13 [1,8,0,7,12,11,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step392976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326815 : Forces 13 101 13 [1,8,0,7,0,11,4,10,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step232167 : Forces 13 101 12 [1,8,0,7,0,11,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326813⟩, True.intro⟩, step326814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232168 : Forces 13 101 12 [1,8,0,7,0,0,4,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step151891 : Forces 13 101 11 [1,8,0,7,0,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step232164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232165⟩, True.intro⟩, step232166⟩, step232167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151892 : Forces 13 101 11 [1,8,0,7,0,0,4,0,6,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step89316 : Forces 13 101 10 [1,8,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151888⟩, True.intro⟩, step151889⟩, step151890⟩, True.intro⟩, step151891⟩, True.intro⟩, step151892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42996 : Forces 13 101 9 [1,8,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89316
  decide +kernel

theorem step89317 : Forces 13 101 10 [1,0,8,7,0,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step232169 : Forces 13 101 12 [1,9,8,7,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step232170 : Forces 13 101 12 [1,9,8,7,11,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step232171 : Forces 13 101 12 [1,9,8,7,0,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step232172 : Forces 13 101 12 [1,9,8,7,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step232173 : Forces 13 101 12 [1,9,8,7,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151893 : Forces 13 101 11 [1,9,8,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232170⟩, step232171⟩, True.intro⟩, step232172⟩, True.intro⟩, step232173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89318 : Forces 13 101 10 [1,9,8,7,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151893
  decide +kernel

theorem step151894 : Forces 13 101 11 [1,0,8,7,9,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step326816 : Forces 13 101 13 [1,10,8,7,9,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326817 : Forces 13 101 13 [1,10,8,7,9,12,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326818 : Forces 13 101 13 [1,10,8,7,9,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326819 : Forces 13 101 13 [1,10,8,7,9,0,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step232174 : Forces 13 101 12 [1,10,8,7,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326817⟩, True.intro⟩, step326818⟩, True.intro⟩, step326819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151895 : Forces 13 101 11 [1,10,8,7,9,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232174
  decide +kernel

theorem step151896 : Forces 13 101 11 [1,0,8,7,9,10,4,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151897 : Forces 13 101 11 [1,0,8,7,9,0,4,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step151898 : Forces 13 101 11 [1,0,8,7,9,0,4,0,6,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89319 : Forces 13 101 10 [1,0,8,7,9,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151896⟩, True.intro⟩, step151897⟩, True.intro⟩, step151898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89320 : Forces 13 101 10 [1,0,8,7,0,9,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step89321 : Forces 13 101 10 [1,0,8,7,0,0,4,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step89322 : Forces 13 101 10 [1,0,8,7,0,0,4,0,6,9,3,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step42997 : Forces 13 101 9 [1,0,8,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89318⟩, True.intro⟩, True.intro⟩, step89319⟩, step89320⟩, True.intro⟩, step89321⟩, True.intro⟩, step89322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89323 : Forces 13 101 10 [1,0,0,7,8,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step232175 : Forces 13 101 12 [1,9,0,7,8,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326820 : Forces 13 101 13 [1,9,11,7,8,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326821 : Forces 13 101 13 [1,9,11,7,8,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step326822 : Forces 13 101 13 [1,9,11,7,8,0,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326823 : Forces 13 101 13 [1,9,11,7,8,0,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step232176 : Forces 13 101 12 [1,9,11,7,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326821⟩, True.intro⟩, step326822⟩, True.intro⟩, step326823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232177 : Forces 13 101 12 [1,9,0,7,8,11,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step232178 : Forces 13 101 12 [1,9,0,7,8,0,4,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step326824 : Forces 13 101 13 [1,9,0,7,8,0,4,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326825 : Forces 13 101 13 [1,9,12,7,8,0,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 8 12 22 ?_
  decide +kernel

theorem step326826 : Forces 13 101 13 [1,9,0,7,8,12,4,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326827 : Forces 13 101 13 [1,9,0,7,8,0,4,12,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step232179 : Forces 13 101 12 [1,9,0,7,8,0,4,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step326824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326825⟩, True.intro⟩, True.intro⟩, step326826⟩, True.intro⟩, step326827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151899 : Forces 13 101 11 [1,9,0,7,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232176⟩, True.intro⟩, True.intro⟩, step232177⟩, True.intro⟩, step232178⟩, True.intro⟩, step232179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89324 : Forces 13 101 10 [1,9,0,7,8,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151899
  decide +kernel

theorem step151900 : Forces 13 101 11 [1,0,9,7,8,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step326828 : Forces 13 101 13 [1,10,9,7,8,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326829 : Forces 13 101 13 [1,10,9,7,8,12,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step326830 : Forces 13 101 13 [1,10,9,7,8,0,4,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step326831 : Forces 13 101 13 [1,10,9,7,8,0,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step232180 : Forces 13 101 12 [1,10,9,7,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326829⟩, True.intro⟩, step326830⟩, True.intro⟩, step326831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151901 : Forces 13 101 11 [1,10,9,7,8,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232180
  decide +kernel

theorem step151902 : Forces 13 101 11 [1,0,9,7,8,10,4,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151903 : Forces 13 101 11 [1,0,9,7,8,0,4,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step151904 : Forces 13 101 11 [1,0,9,7,8,0,4,0,6,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89325 : Forces 13 101 10 [1,0,9,7,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151902⟩, True.intro⟩, step151903⟩, True.intro⟩, step151904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89326 : Forces 13 101 10 [1,0,0,7,8,9,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89327 : Forces 13 101 10 [1,0,0,7,8,0,4,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step89328 : Forces 13 101 10 [1,0,0,7,8,0,4,0,6,9,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step42998 : Forces 13 101 9 [1,0,0,7,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89324⟩, step89325⟩, True.intro⟩, True.intro⟩, step89326⟩, True.intro⟩, step89327⟩, True.intro⟩, step89328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89329 : Forces 13 101 10 [1,0,0,7,0,8,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step232181 : Forces 13 101 12 [1,9,0,7,0,8,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392979 : Forces 13 101 14 [1,9,11,7,0,8,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392980 : Forces 13 101 14 [1,9,11,7,13,8,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step427521 : Forces 13 101 15 [1,9,11,7,0,8,4,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427522 : Forces 13 101 15 [1,9,11,7,14,8,4,13,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step427523 : Forces 13 101 15 [1,9,11,7,0,8,4,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392981 : Forces 13 101 14 [1,9,11,7,0,8,4,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step427521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392982 : Forces 13 101 14 [1,9,11,7,0,8,4,0,6,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326832 : Forces 13 101 13 [1,9,11,7,0,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392980⟩, True.intro⟩, True.intro⟩, step392981⟩, True.intro⟩, step392982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232182 : Forces 13 101 12 [1,9,11,7,0,8,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326832
  decide +kernel

theorem step392983 : Forces 13 101 14 [1,9,0,7,11,8,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392984 : Forces 13 101 14 [1,9,13,7,11,8,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step392985 : Forces 13 101 14 [1,9,0,7,11,8,4,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392986 : Forces 13 101 14 [1,9,0,7,11,8,4,0,6,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326833 : Forces 13 101 13 [1,9,0,7,11,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step392983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392985⟩, True.intro⟩, step392986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232183 : Forces 13 101 12 [1,9,0,7,11,8,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326833
  decide +kernel

theorem step392987 : Forces 13 101 14 [1,9,0,7,0,8,4,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392988 : Forces 13 101 14 [1,9,13,7,0,8,4,11,6,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step392989 : Forces 13 101 14 [1,9,0,7,13,8,4,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step392990 : Forces 13 101 14 [1,9,0,7,0,8,4,11,6,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step326834 : Forces 13 101 13 [1,9,0,7,0,8,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step392987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392988⟩, True.intro⟩, step392989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232184 : Forces 13 101 12 [1,9,0,7,0,8,4,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326834
  decide +kernel

theorem step392991 : Forces 13 101 14 [1,9,0,7,0,8,4,0,6,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392992 : Forces 13 101 14 [1,9,13,7,0,8,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 12 22 ?_
  decide +kernel

theorem step392993 : Forces 13 101 14 [1,9,0,7,13,8,4,0,6,11,3,2] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step392994 : Forces 13 101 14 [1,9,0,7,0,8,4,13,6,11,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step326835 : Forces 13 101 13 [1,9,0,7,0,8,4,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step392991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392992⟩, True.intro⟩, step392993⟩, True.intro⟩, True.intro⟩, step392994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232185 : Forces 13 101 12 [1,9,0,7,0,8,4,0,6,11,3,2] [] Required := by
  refine advance 5 7 ?_ step326835
  decide +kernel

theorem step151905 : Forces 13 101 11 [1,9,0,7,0,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232182⟩, True.intro⟩, step232183⟩, True.intro⟩, True.intro⟩, step232184⟩, True.intro⟩, step232185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89330 : Forces 13 101 10 [1,9,0,7,0,8,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151905
  decide +kernel

theorem step89331 : Forces 13 101 10 [1,0,9,7,0,8,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step89332 : Forces 13 101 10 [1,0,0,7,9,8,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89333 : Forces 13 101 10 [1,0,0,7,0,8,4,9,6,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89334 : Forces 13 101 10 [1,0,0,7,0,8,4,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42999 : Forces 13 101 9 [1,0,0,7,0,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89330⟩, step89331⟩, True.intro⟩, step89332⟩, True.intro⟩, True.intro⟩, step89333⟩, True.intro⟩, step89334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89335 : Forces 13 101 10 [1,0,0,7,0,0,4,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step232186 : Forces 13 101 12 [1,9,0,7,0,0,4,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step232187 : Forces 13 101 12 [1,9,11,7,0,0,4,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step232188 : Forces 13 101 12 [1,9,0,7,11,0,4,8,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step232189 : Forces 13 101 12 [1,9,0,7,0,11,4,8,6,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520628e294626414834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step232190 : Forces 13 101 12 [1,9,0,7,0,0,4,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step151906 : Forces 13 101 11 [1,9,0,7,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step232186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232187⟩, True.intro⟩, step232188⟩, step232189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89336 : Forces 13 101 10 [1,9,0,7,0,0,4,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151906
  decide +kernel

theorem step151907 : Forces 13 101 11 [1,0,9,7,0,0,4,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step392995 : Forces 13 101 14 [1,10,9,7,0,0,4,8,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step392996 : Forces 13 101 14 [1,10,9,7,13,0,4,8,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step442697 : Forces 13 101 16 [1,10,9,7,0,13,4,8,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442698 : Forces 13 101 16 [1,10,9,7,15,13,4,8,6,0,3,2] [] Required := by
  refine collision 2 5 5 9 31 ?_
  decide +kernel

theorem step442699 : Forces 13 101 16 [1,10,9,7,0,13,4,8,6,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step427524 : Forces 13 101 15 [1,10,9,7,0,13,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step442697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392997 : Forces 13 101 14 [1,10,9,7,0,13,4,8,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427524
  decide +kernel

theorem step392998 : Forces 13 101 14 [1,10,9,7,0,0,4,8,6,13,3,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step326836 : Forces 13 101 13 [1,10,9,7,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step392995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392996⟩, step392997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232191 : Forces 13 101 12 [1,10,9,7,0,0,4,8,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326836
  decide +kernel

theorem step151908 : Forces 13 101 11 [1,10,9,7,0,0,4,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232191
  decide +kernel

theorem step151909 : Forces 13 101 11 [1,0,9,7,10,0,4,8,6,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151910 : Forces 13 101 11 [1,0,9,7,0,10,4,8,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step151911 : Forces 13 101 11 [1,0,9,7,0,0,4,8,6,10,3,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step89337 : Forces 13 101 10 [1,0,9,7,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step151907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151908⟩, True.intro⟩, True.intro⟩, step151909⟩, step151910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89338 : Forces 13 101 10 [1,0,0,7,9,0,4,8,6,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89339 : Forces 13 101 10 [1,0,0,7,0,9,4,8,6,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89340 : Forces 13 101 10 [1,0,0,7,0,0,4,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step43000 : Forces 13 101 9 [1,0,0,7,0,0,4,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step89335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89336⟩, step89337⟩, True.intro⟩, step89338⟩, step89339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43001 : Forces 13 101 9 [1,0,0,7,0,0,4,0,6,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0xc9683913c72905922082),(967,p 0x990838f34529048e1882),(968,p 0x890838f34529048a1082),(968,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step19288 : Forces 13 101 8 [1,0,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42996⟩, step42997⟩, True.intro⟩, step42998⟩, step42999⟩, True.intro⟩, step43000⟩, True.intro⟩, step43001⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
