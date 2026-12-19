import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24531 : Forces 13 101 9 [1,2,0,0,6,0,0,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24532 : Forces 13 101 9 [1,2,8,0,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 80 [(2,p 0x3262926554c931478c41862083102),(1,p 0x3262925d54c831468a41852082902),(5,p 0x32629255344731468a41852082902),(16,p 0xa52889e318c)] ?_
  decide +kernel

theorem step106347 : Forces 13 101 11 [1,2,0,8,6,0,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step106348 : Forces 13 101 11 [1,2,10,8,6,0,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step171914 : Forces 13 101 12 [1,2,0,8,6,10,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171915 : Forces 13 101 12 [1,2,11,8,6,10,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259784 : Forces 13 101 13 [1,2,0,8,6,10,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259785 : Forces 13 101 13 [1,2,12,8,6,10,11,0,7,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step351900 : Forces 13 101 14 [1,2,0,8,6,10,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351901 : Forces 13 101 14 [1,2,13,8,6,10,11,12,7,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step432678 : Forces 13 101 16 [1,2,0,8,6,10,11,12,7,13,5,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step432679 : Forces 13 101 16 [1,2,15,8,6,10,11,12,7,13,5,4] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step405271 : Forces 13 101 15 [1,2,0,8,6,10,11,12,7,13,5,4] [] Required := by
  refine splitGap ?_ step432678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351902 : Forces 13 101 14 [1,2,0,8,6,10,11,12,7,13,5,4] [] Required := by
  refine advance 3 5 ?_ step405271
  decide +kernel

theorem step259786 : Forces 13 101 13 [1,2,0,8,6,10,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step351900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259787 : Forces 13 101 13 [1,2,0,8,6,10,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171916 : Forces 13 101 12 [1,2,0,8,6,10,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259786⟩, True.intro⟩, step259787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259788 : Forces 13 101 13 [1,2,0,8,6,10,0,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259789 : Forces 13 101 13 [1,2,12,8,6,10,0,11,7,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step351903 : Forces 13 101 14 [1,2,0,8,6,10,12,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351904 : Forces 13 101 14 [1,2,13,8,6,10,12,11,7,0,5,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step351905 : Forces 13 101 14 [1,2,0,8,6,10,12,11,7,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step259790 : Forces 13 101 13 [1,2,0,8,6,10,12,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step351903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259791 : Forces 13 101 13 [1,2,0,8,6,10,0,11,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step171917 : Forces 13 101 12 [1,2,0,8,6,10,0,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step259788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259790⟩, True.intro⟩, True.intro⟩, step259791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171918 : Forces 13 101 12 [1,2,0,8,6,10,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106349 : Forces 13 101 11 [1,2,0,8,6,10,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171916⟩, step171917⟩, True.intro⟩, step171918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171919 : Forces 13 101 12 [1,2,0,8,6,0,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171920 : Forces 13 101 12 [1,2,11,8,6,0,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259792 : Forces 13 101 13 [1,2,0,8,6,11,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259793 : Forces 13 101 13 [1,2,12,8,6,11,10,0,7,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step351906 : Forces 13 101 14 [1,2,0,8,6,11,10,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351907 : Forces 13 101 14 [1,2,13,8,6,11,10,12,7,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step351908 : Forces 13 101 14 [1,2,0,8,6,11,10,12,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step259794 : Forces 13 101 13 [1,2,0,8,6,11,10,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step351906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259795 : Forces 13 101 13 [1,2,0,8,6,11,10,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171921 : Forces 13 101 12 [1,2,0,8,6,11,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259794⟩, True.intro⟩, step259795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259796 : Forces 13 101 13 [1,2,0,8,6,0,10,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259797 : Forces 13 101 13 [1,2,12,8,6,0,10,11,7,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step259798 : Forces 13 101 13 [1,2,0,8,6,12,10,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259799 : Forces 13 101 13 [1,2,0,8,6,0,10,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171922 : Forces 13 101 12 [1,2,0,8,6,0,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step259796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259797⟩, True.intro⟩, True.intro⟩, step259798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259800 : Forces 13 101 13 [1,2,0,8,6,0,10,0,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259801 : Forces 13 101 13 [1,2,12,8,6,0,10,0,7,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step259802 : Forces 13 101 13 [1,2,0,8,6,12,10,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step351909 : Forces 13 101 14 [1,2,0,8,6,0,10,12,7,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351910 : Forces 13 101 14 [1,2,13,8,6,0,10,12,7,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351911 : Forces 13 101 14 [1,2,0,8,6,13,10,12,7,11,5,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step259803 : Forces 13 101 13 [1,2,0,8,6,0,10,12,7,11,5,4] [] Required := by
  refine splitGap ?_ step351909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351910⟩, True.intro⟩, True.intro⟩, step351911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171923 : Forces 13 101 12 [1,2,0,8,6,0,10,0,7,11,5,4] [] Required := by
  refine splitGap ?_ step259800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259801⟩, True.intro⟩, True.intro⟩, step259802⟩, True.intro⟩, step259803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106350 : Forces 13 101 11 [1,2,0,8,6,0,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171920⟩, True.intro⟩, True.intro⟩, step171921⟩, True.intro⟩, step171922⟩, True.intro⟩, step171923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171924 : Forces 13 101 12 [1,2,0,8,6,0,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171925 : Forces 13 101 12 [1,2,11,8,6,0,0,10,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171926 : Forces 13 101 12 [1,2,0,8,6,11,0,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step259804 : Forces 13 101 13 [1,2,0,8,6,0,11,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259805 : Forces 13 101 13 [1,2,12,8,6,0,11,10,7,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step351912 : Forces 13 101 14 [1,2,0,8,6,12,11,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351913 : Forces 13 101 14 [1,2,13,8,6,12,11,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step351914 : Forces 13 101 14 [1,2,0,8,6,12,11,10,7,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step259806 : Forces 13 101 13 [1,2,0,8,6,12,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step351912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259807 : Forces 13 101 13 [1,2,0,8,6,0,11,10,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171927 : Forces 13 101 12 [1,2,0,8,6,0,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259805⟩, True.intro⟩, True.intro⟩, step259806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171928 : Forces 13 101 12 [1,2,0,8,6,0,0,10,7,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step106351 : Forces 13 101 11 [1,2,0,8,6,0,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step171924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171925⟩, True.intro⟩, True.intro⟩, step171926⟩, step171927⟩, True.intro⟩, True.intro⟩, step171928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171929 : Forces 13 101 12 [1,2,0,8,6,0,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step171930 : Forces 13 101 12 [1,2,11,8,6,0,0,0,7,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step171931 : Forces 13 101 12 [1,2,0,8,6,11,0,0,7,10,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step259808 : Forces 13 101 13 [1,2,0,8,6,0,11,0,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259809 : Forces 13 101 13 [1,2,12,8,6,0,11,0,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259810 : Forces 13 101 13 [1,2,0,8,6,12,11,0,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step259811 : Forces 13 101 13 [1,2,0,8,6,0,11,12,7,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step171932 : Forces 13 101 12 [1,2,0,8,6,0,11,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step259808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259809⟩, True.intro⟩, True.intro⟩, step259810⟩, True.intro⟩, step259811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259812 : Forces 13 101 13 [1,2,0,8,6,0,0,11,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step259813 : Forces 13 101 13 [1,2,12,8,6,0,0,11,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259814 : Forces 13 101 13 [1,2,0,8,6,12,0,11,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step259815 : Forces 13 101 13 [1,2,0,8,6,0,12,11,7,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171933 : Forces 13 101 12 [1,2,0,8,6,0,0,11,7,10,5,4] [] Required := by
  refine splitGap ?_ step259812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259813⟩, True.intro⟩, True.intro⟩, step259814⟩, step259815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106352 : Forces 13 101 11 [1,2,0,8,6,0,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step171929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171930⟩, True.intro⟩, True.intro⟩, step171931⟩, step171932⟩, step171933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54975 : Forces 13 101 10 [1,2,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106348⟩, True.intro⟩, True.intro⟩, step106349⟩, step106350⟩, step106351⟩, True.intro⟩, step106352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24533 : Forces 13 101 9 [1,2,0,8,6,0,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54975
  decide +kernel

theorem step106353 : Forces 13 101 11 [1,2,0,0,6,8,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step106354 : Forces 13 101 11 [1,2,10,0,6,8,0,0,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step171934 : Forces 13 101 12 [1,2,0,10,6,8,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171935 : Forces 13 101 12 [1,2,11,10,6,8,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step259816 : Forces 13 101 13 [1,2,0,10,6,8,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259817 : Forces 13 101 13 [1,2,12,10,6,8,11,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step259818 : Forces 13 101 13 [1,2,0,10,6,8,11,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259819 : Forces 13 101 13 [1,2,0,10,6,8,11,0,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step171936 : Forces 13 101 12 [1,2,0,10,6,8,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259818⟩, True.intro⟩, step259819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259820 : Forces 13 101 13 [1,2,0,10,6,8,0,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259821 : Forces 13 101 13 [1,2,12,10,6,8,0,11,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351915 : Forces 13 101 14 [1,2,0,10,6,8,12,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351916 : Forces 13 101 14 [1,2,13,10,6,8,12,11,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step351917 : Forces 13 101 14 [1,2,0,10,6,8,12,11,7,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step259822 : Forces 13 101 13 [1,2,0,10,6,8,12,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step351915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259823 : Forces 13 101 13 [1,2,0,10,6,8,0,11,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step171937 : Forces 13 101 12 [1,2,0,10,6,8,0,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step259820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259822⟩, True.intro⟩, True.intro⟩, step259823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171938 : Forces 13 101 12 [1,2,0,10,6,8,0,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106355 : Forces 13 101 11 [1,2,0,10,6,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171936⟩, step171937⟩, True.intro⟩, step171938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171939 : Forces 13 101 12 [1,2,0,0,6,8,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step171940 : Forces 13 101 12 [1,2,11,0,6,8,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step259824 : Forces 13 101 13 [1,2,0,11,6,8,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259825 : Forces 13 101 13 [1,2,12,11,6,8,10,0,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351918 : Forces 13 101 14 [1,2,0,11,6,8,10,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351919 : Forces 13 101 14 [1,2,13,11,6,8,10,12,7,0,5,4] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step351920 : Forces 13 101 14 [1,2,0,11,6,8,10,12,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step259826 : Forces 13 101 13 [1,2,0,11,6,8,10,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step351918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259827 : Forces 13 101 13 [1,2,0,11,6,8,10,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171941 : Forces 13 101 12 [1,2,0,11,6,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259826⟩, True.intro⟩, step259827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171942 : Forces 13 101 12 [1,2,0,0,6,8,10,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171943 : Forces 13 101 12 [1,2,0,0,6,8,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106356 : Forces 13 101 11 [1,2,0,0,6,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171940⟩, step171941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171942⟩, True.intro⟩, step171943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171944 : Forces 13 101 12 [1,2,0,0,6,8,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step171945 : Forces 13 101 12 [1,2,11,0,6,8,0,10,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step171946 : Forces 13 101 12 [1,2,0,11,6,8,0,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step259828 : Forces 13 101 13 [1,2,0,0,6,8,11,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259829 : Forces 13 101 13 [1,2,12,0,6,8,11,10,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step351921 : Forces 13 101 14 [1,2,0,12,6,8,11,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351922 : Forces 13 101 14 [1,2,13,12,6,8,11,10,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step351923 : Forces 13 101 14 [1,2,0,12,6,8,11,10,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259830 : Forces 13 101 13 [1,2,0,12,6,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step351921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259831 : Forces 13 101 13 [1,2,0,0,6,8,11,10,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171947 : Forces 13 101 12 [1,2,0,0,6,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259829⟩, step259830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259832 : Forces 13 101 13 [1,2,0,0,6,8,0,10,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259833 : Forces 13 101 13 [1,2,12,0,6,8,0,10,7,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step259834 : Forces 13 101 13 [1,2,0,12,6,8,0,10,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step259835 : Forces 13 101 13 [1,2,0,0,6,8,12,10,7,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step171948 : Forces 13 101 12 [1,2,0,0,6,8,0,10,7,11,5,4] [] Required := by
  refine splitGap ?_ step259832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259833⟩, step259834⟩, True.intro⟩, True.intro⟩, step259835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106357 : Forces 13 101 11 [1,2,0,0,6,8,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step171944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171945⟩, step171946⟩, True.intro⟩, True.intro⟩, step171947⟩, True.intro⟩, True.intro⟩, step171948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171949 : Forces 13 101 12 [1,2,0,0,6,8,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step171950 : Forces 13 101 12 [1,2,11,0,6,8,0,0,7,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step171951 : Forces 13 101 12 [1,2,0,11,6,8,0,0,7,10,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171952 : Forces 13 101 12 [1,2,0,0,6,8,11,0,7,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step259836 : Forces 13 101 13 [1,2,0,0,6,8,0,11,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step259837 : Forces 13 101 13 [1,2,12,0,6,8,0,11,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259838 : Forces 13 101 13 [1,2,0,12,6,8,0,11,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step259839 : Forces 13 101 13 [1,2,0,0,6,8,12,11,7,10,5,4] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step171953 : Forces 13 101 12 [1,2,0,0,6,8,0,11,7,10,5,4] [] Required := by
  refine splitGap ?_ step259836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259837⟩, step259838⟩, True.intro⟩, True.intro⟩, step259839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106358 : Forces 13 101 11 [1,2,0,0,6,8,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step171949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171950⟩, step171951⟩, True.intro⟩, True.intro⟩, step171952⟩, step171953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54976 : Forces 13 101 10 [1,2,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106354⟩, step106355⟩, True.intro⟩, True.intro⟩, step106356⟩, step106357⟩, True.intro⟩, step106358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24534 : Forces 13 101 9 [1,2,0,0,6,8,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54976
  decide +kernel

theorem step106359 : Forces 13 101 11 [1,2,0,0,6,0,8,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step171954 : Forces 13 101 12 [1,2,10,0,6,0,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step171955 : Forces 13 101 12 [1,2,10,11,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step405272 : Forces 13 101 15 [1,2,10,0,6,11,8,0,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405273 : Forces 13 101 15 [1,2,10,14,6,11,8,0,7,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step432680 : Forces 13 101 16 [1,2,10,0,6,11,8,14,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432681 : Forces 13 101 16 [1,2,10,15,6,11,8,14,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step432682 : Forces 13 101 16 [1,2,10,0,6,11,8,14,7,15,5,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step405274 : Forces 13 101 15 [1,2,10,0,6,11,8,14,7,0,5,4] [] Required := by
  refine splitGap ?_ step432680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405275 : Forces 13 101 15 [1,2,10,0,6,11,8,0,7,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step351924 : Forces 13 101 14 [1,2,10,0,6,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step405272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405274⟩, True.intro⟩, step405275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259840 : Forces 13 101 13 [1,2,10,0,6,11,8,0,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step351924
  decide +kernel

theorem step171956 : Forces 13 101 12 [1,2,10,0,6,11,8,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step259840
  decide +kernel

theorem step405276 : Forces 13 101 15 [1,2,10,0,6,0,8,11,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405277 : Forces 13 101 15 [1,2,10,14,6,0,8,11,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step432683 : Forces 13 101 16 [1,2,10,0,6,14,8,11,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432684 : Forces 13 101 16 [1,2,10,15,6,14,8,11,7,0,5,4] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step432685 : Forces 13 101 16 [1,2,10,0,6,14,8,11,7,15,5,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step405278 : Forces 13 101 15 [1,2,10,0,6,14,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step432683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405279 : Forces 13 101 15 [1,2,10,0,6,0,8,11,7,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step351925 : Forces 13 101 14 [1,2,10,0,6,0,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step405276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405277⟩, True.intro⟩, step405278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259841 : Forces 13 101 13 [1,2,10,0,6,0,8,11,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step351925
  decide +kernel

theorem step171957 : Forces 13 101 12 [1,2,10,0,6,0,8,11,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step259841
  decide +kernel

theorem step171958 : Forces 13 101 12 [1,2,10,0,6,0,8,0,7,11,5,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step106360 : Forces 13 101 11 [1,2,10,0,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171955⟩, True.intro⟩, step171956⟩, True.intro⟩, step171957⟩, True.intro⟩, step171958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171959 : Forces 13 101 12 [1,2,0,10,6,0,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171960 : Forces 13 101 12 [1,2,11,10,6,0,8,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step259842 : Forces 13 101 13 [1,2,0,10,6,11,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259843 : Forces 13 101 13 [1,2,12,10,6,11,8,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step259844 : Forces 13 101 13 [1,2,0,10,6,11,8,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259845 : Forces 13 101 13 [1,2,0,10,6,11,8,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171961 : Forces 13 101 12 [1,2,0,10,6,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259844⟩, True.intro⟩, step259845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259846 : Forces 13 101 13 [1,2,0,10,6,0,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259847 : Forces 13 101 13 [1,2,12,10,6,0,8,11,7,0,5,4] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step259848 : Forces 13 101 13 [1,2,0,10,6,12,8,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step259849 : Forces 13 101 13 [1,2,0,10,6,0,8,11,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171962 : Forces 13 101 12 [1,2,0,10,6,0,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step259846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259847⟩, True.intro⟩, True.intro⟩, step259848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171963 : Forces 13 101 12 [1,2,0,10,6,0,8,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106361 : Forces 13 101 11 [1,2,0,10,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171960⟩, True.intro⟩, True.intro⟩, step171961⟩, True.intro⟩, step171962⟩, True.intro⟩, step171963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171964 : Forces 13 101 12 [1,2,0,0,6,10,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step259850 : Forces 13 101 13 [1,2,11,0,6,10,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step259851 : Forces 13 101 13 [1,2,11,12,6,10,8,0,7,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step432686 : Forces 13 101 16 [1,2,11,0,6,10,8,12,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449299 : Forces 13 101 18 [1,2,11,15,6,10,8,12,7,0,5,4] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449300 : Forces 13 101 18 [1,2,11,15,6,10,8,12,7,17,5,4] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step444638 : Forces 13 101 17 [1,2,11,15,6,10,8,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step449299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432687 : Forces 13 101 16 [1,2,11,15,6,10,8,12,7,0,5,4] [] Required := by
  refine advance 4 6 ?_ step444638
  decide +kernel

theorem step432688 : Forces 13 101 16 [1,2,11,0,6,10,8,12,7,15,5,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step405280 : Forces 13 101 15 [1,2,11,0,6,10,8,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step432686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351926 : Forces 13 101 14 [1,2,11,0,6,10,8,12,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405280
  decide +kernel

theorem step259852 : Forces 13 101 13 [1,2,11,0,6,10,8,12,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step351926
  decide +kernel

theorem step259853 : Forces 13 101 13 [1,2,11,0,6,10,8,0,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step171965 : Forces 13 101 12 [1,2,11,0,6,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259852⟩, True.intro⟩, step259853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259854 : Forces 13 101 13 [1,2,0,11,6,10,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259855 : Forces 13 101 13 [1,2,12,11,6,10,8,0,7,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step259856 : Forces 13 101 13 [1,2,0,11,6,10,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259857 : Forces 13 101 13 [1,2,0,11,6,10,8,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171966 : Forces 13 101 12 [1,2,0,11,6,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259856⟩, True.intro⟩, step259857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171967 : Forces 13 101 12 [1,2,0,0,6,10,8,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171968 : Forces 13 101 12 [1,2,0,0,6,10,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106362 : Forces 13 101 11 [1,2,0,0,6,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171965⟩, step171966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171967⟩, True.intro⟩, step171968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171969 : Forces 13 101 12 [1,2,0,0,6,0,8,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step259858 : Forces 13 101 13 [1,2,11,0,6,0,8,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step259859 : Forces 13 101 13 [1,2,11,12,6,0,8,10,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step259860 : Forces 13 101 13 [1,2,11,0,6,12,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259861 : Forces 13 101 13 [1,2,11,0,6,0,8,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171970 : Forces 13 101 12 [1,2,11,0,6,0,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259859⟩, True.intro⟩, step259860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171971 : Forces 13 101 12 [1,2,0,11,6,0,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step171972 : Forces 13 101 12 [1,2,0,0,6,11,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step171973 : Forces 13 101 12 [1,2,0,0,6,0,8,10,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106363 : Forces 13 101 11 [1,2,0,0,6,0,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step171969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171970⟩, step171971⟩, True.intro⟩, step171972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171974 : Forces 13 101 12 [1,2,0,0,6,0,8,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step171975 : Forces 13 101 12 [1,2,11,0,6,0,8,0,7,10,5,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step171976 : Forces 13 101 12 [1,2,0,11,6,0,8,0,7,10,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171977 : Forces 13 101 12 [1,2,0,0,6,11,8,0,7,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step171978 : Forces 13 101 12 [1,2,0,0,6,0,8,11,7,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step106364 : Forces 13 101 11 [1,2,0,0,6,0,8,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step171974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171975⟩, step171976⟩, True.intro⟩, step171977⟩, True.intro⟩, step171978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54977 : Forces 13 101 10 [1,2,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106360⟩, step106361⟩, True.intro⟩, step106362⟩, True.intro⟩, step106363⟩, True.intro⟩, step106364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24535 : Forces 13 101 9 [1,2,0,0,6,0,8,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54977
  decide +kernel

theorem step106365 : Forces 13 101 11 [1,2,0,0,6,0,0,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step106366 : Forces 13 101 11 [1,2,10,0,6,0,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step171979 : Forces 13 101 12 [1,2,0,10,6,0,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171980 : Forces 13 101 12 [1,2,11,10,6,0,0,8,7,0,5,4] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step259862 : Forces 13 101 13 [1,2,0,10,6,11,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259863 : Forces 13 101 13 [1,2,12,10,6,11,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259864 : Forces 13 101 13 [1,2,0,10,6,11,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259865 : Forces 13 101 13 [1,2,0,10,6,11,0,8,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171981 : Forces 13 101 12 [1,2,0,10,6,11,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259864⟩, True.intro⟩, True.intro⟩, step259865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259866 : Forces 13 101 13 [1,2,0,10,6,0,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259867 : Forces 13 101 13 [1,2,12,10,6,0,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351927 : Forces 13 101 14 [1,2,0,10,6,12,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351928 : Forces 13 101 14 [1,2,13,10,6,12,11,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351929 : Forces 13 101 14 [1,2,0,10,6,12,11,8,7,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step259868 : Forces 13 101 13 [1,2,0,10,6,12,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step351927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259869 : Forces 13 101 13 [1,2,0,10,6,0,11,8,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171982 : Forces 13 101 12 [1,2,0,10,6,0,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259867⟩, True.intro⟩, True.intro⟩, step259868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171983 : Forces 13 101 12 [1,2,0,10,6,0,0,8,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106367 : Forces 13 101 11 [1,2,0,10,6,0,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step171979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171980⟩, True.intro⟩, True.intro⟩, step171981⟩, step171982⟩, True.intro⟩, True.intro⟩, step171983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171984 : Forces 13 101 12 [1,2,0,0,6,10,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step171985 : Forces 13 101 12 [1,2,11,0,6,10,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step259870 : Forces 13 101 13 [1,2,0,11,6,10,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259871 : Forces 13 101 13 [1,2,12,11,6,10,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259872 : Forces 13 101 13 [1,2,0,11,6,10,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259873 : Forces 13 101 13 [1,2,0,11,6,10,0,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171986 : Forces 13 101 12 [1,2,0,11,6,10,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259872⟩, True.intro⟩, True.intro⟩, step259873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259874 : Forces 13 101 13 [1,2,0,0,6,10,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259875 : Forces 13 101 13 [1,2,12,0,6,10,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351930 : Forces 13 101 14 [1,2,0,12,6,10,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351931 : Forces 13 101 14 [1,2,13,12,6,10,11,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351932 : Forces 13 101 14 [1,2,0,12,6,10,11,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259876 : Forces 13 101 13 [1,2,0,12,6,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step351930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259877 : Forces 13 101 13 [1,2,0,0,6,10,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171987 : Forces 13 101 12 [1,2,0,0,6,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259875⟩, step259876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171988 : Forces 13 101 12 [1,2,0,0,6,10,0,8,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106368 : Forces 13 101 11 [1,2,0,0,6,10,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step171984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171985⟩, step171986⟩, True.intro⟩, True.intro⟩, step171987⟩, True.intro⟩, True.intro⟩, step171988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171989 : Forces 13 101 12 [1,2,0,0,6,0,10,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step259878 : Forces 13 101 13 [1,2,11,0,6,0,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step259879 : Forces 13 101 13 [1,2,11,12,6,0,10,8,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step259880 : Forces 13 101 13 [1,2,11,0,6,12,10,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259881 : Forces 13 101 13 [1,2,11,0,6,0,10,8,7,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step171990 : Forces 13 101 12 [1,2,11,0,6,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step259879⟩, True.intro⟩, step259880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259882 : Forces 13 101 13 [1,2,0,11,6,0,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259883 : Forces 13 101 13 [1,2,12,11,6,0,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259884 : Forces 13 101 13 [1,2,0,11,6,12,10,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259885 : Forces 13 101 13 [1,2,0,11,6,0,10,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171991 : Forces 13 101 12 [1,2,0,11,6,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259883⟩, True.intro⟩, True.intro⟩, step259884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259886 : Forces 13 101 13 [1,2,0,0,6,11,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step259887 : Forces 13 101 13 [1,2,12,0,6,11,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259888 : Forces 13 101 13 [1,2,0,12,6,11,10,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259889 : Forces 13 101 13 [1,2,0,0,6,11,10,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171992 : Forces 13 101 12 [1,2,0,0,6,11,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259887⟩, step259888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171993 : Forces 13 101 12 [1,2,0,0,6,0,10,8,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106369 : Forces 13 101 11 [1,2,0,0,6,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step171989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171990⟩, step171991⟩, True.intro⟩, step171992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106370 : Forces 13 101 11 [1,2,0,0,6,0,0,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step54978 : Forces 13 101 10 [1,2,0,0,6,0,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step106365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106366⟩, step106367⟩, True.intro⟩, step106368⟩, step106369⟩, True.intro⟩, True.intro⟩, step106370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24536 : Forces 13 101 9 [1,2,0,0,6,0,0,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54978
  decide +kernel

theorem step24537 : Forces 13 101 9 [1,2,0,0,6,0,0,0,7,8,5,4] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11051 : Forces 13 101 8 [1,2,0,0,6,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step24531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24532⟩, step24533⟩, True.intro⟩, step24534⟩, step24535⟩, step24536⟩, True.intro⟩, step24537⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
