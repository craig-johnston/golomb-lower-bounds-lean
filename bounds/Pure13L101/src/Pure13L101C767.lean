import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66849 : Forces 13 101 10 [1,7,0,0,6,0,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step122406 : Forces 13 101 11 [1,7,9,0,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step122407 : Forces 13 101 11 [1,7,9,10,6,0,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step122408 : Forces 13 101 11 [1,7,9,0,6,10,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step195703 : Forces 13 101 12 [1,7,9,0,6,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195704 : Forces 13 101 12 [1,7,9,11,6,0,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step195705 : Forces 13 101 12 [1,7,9,0,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step284703 : Forces 13 101 13 [1,7,9,0,6,0,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284704 : Forces 13 101 13 [1,7,9,12,6,0,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step366427 : Forces 13 101 14 [1,7,9,0,6,12,10,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366428 : Forces 13 101 14 [1,7,9,13,6,12,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step366429 : Forces 13 101 14 [1,7,9,0,6,12,10,11,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284705 : Forces 13 101 13 [1,7,9,0,6,12,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284706 : Forces 13 101 13 [1,7,9,0,6,0,10,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195706 : Forces 13 101 12 [1,7,9,0,6,0,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284704⟩, True.intro⟩, step284705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195707 : Forces 13 101 12 [1,7,9,0,6,0,10,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122409 : Forces 13 101 11 [1,7,9,0,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195704⟩, True.intro⟩, step195705⟩, True.intro⟩, step195706⟩, True.intro⟩, step195707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195708 : Forces 13 101 12 [1,7,9,0,6,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step195709 : Forces 13 101 12 [1,7,9,11,6,0,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step195710 : Forces 13 101 12 [1,7,9,0,6,11,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step284707 : Forces 13 101 13 [1,7,9,0,6,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284708 : Forces 13 101 13 [1,7,9,12,6,0,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step366430 : Forces 13 101 14 [1,7,9,0,6,12,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366431 : Forces 13 101 14 [1,7,9,13,6,12,11,10,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step366432 : Forces 13 101 14 [1,7,9,0,6,12,11,10,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284709 : Forces 13 101 13 [1,7,9,0,6,12,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284710 : Forces 13 101 13 [1,7,9,0,6,0,11,10,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195711 : Forces 13 101 12 [1,7,9,0,6,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284708⟩, True.intro⟩, step284709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195712 : Forces 13 101 12 [1,7,9,0,6,0,0,10,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122410 : Forces 13 101 11 [1,7,9,0,6,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195709⟩, True.intro⟩, step195710⟩, step195711⟩, True.intro⟩, True.intro⟩, step195712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122411 : Forces 13 101 11 [1,7,9,0,6,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 8 11 16 ?_
  decide +kernel

theorem step66850 : Forces 13 101 10 [1,7,9,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122407⟩, True.intro⟩, step122408⟩, step122409⟩, step122410⟩, True.intro⟩, step122411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122412 : Forces 13 101 11 [1,7,0,9,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122413 : Forces 13 101 11 [1,7,10,9,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195713 : Forces 13 101 12 [1,7,0,9,6,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195714 : Forces 13 101 12 [1,7,11,9,6,10,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step284711 : Forces 13 101 13 [1,7,0,9,6,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284712 : Forces 13 101 13 [1,7,12,9,6,10,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284713 : Forces 13 101 13 [1,7,0,9,6,10,11,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step284714 : Forces 13 101 13 [1,7,0,9,6,10,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195715 : Forces 13 101 12 [1,7,0,9,6,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284713⟩, True.intro⟩, step284714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195716 : Forces 13 101 12 [1,7,0,9,6,10,0,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step195717 : Forces 13 101 12 [1,7,0,9,6,10,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122414 : Forces 13 101 11 [1,7,0,9,6,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195715⟩, step195716⟩, True.intro⟩, step195717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195718 : Forces 13 101 12 [1,7,0,9,6,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284715 : Forces 13 101 13 [1,7,11,9,6,0,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284716 : Forces 13 101 13 [1,7,11,9,6,12,10,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step284717 : Forces 13 101 13 [1,7,11,9,6,0,10,12,4,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step284718 : Forces 13 101 13 [1,7,11,9,6,0,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195719 : Forces 13 101 12 [1,7,11,9,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284716⟩, True.intro⟩, step284717⟩, True.intro⟩, step284718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284719 : Forces 13 101 13 [1,7,0,9,6,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284720 : Forces 13 101 13 [1,7,12,9,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284721 : Forces 13 101 13 [1,7,0,9,6,11,10,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284722 : Forces 13 101 13 [1,7,0,9,6,11,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195720 : Forces 13 101 12 [1,7,0,9,6,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284721⟩, True.intro⟩, step284722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195721 : Forces 13 101 12 [1,7,0,9,6,0,10,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step195722 : Forces 13 101 12 [1,7,0,9,6,0,10,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122415 : Forces 13 101 11 [1,7,0,9,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195719⟩, True.intro⟩, True.intro⟩, step195720⟩, True.intro⟩, step195721⟩, True.intro⟩, step195722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195723 : Forces 13 101 12 [1,7,0,9,6,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195724 : Forces 13 101 12 [1,7,11,9,6,0,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step284723 : Forces 13 101 13 [1,7,0,9,6,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284724 : Forces 13 101 13 [1,7,12,9,6,11,0,10,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step284725 : Forces 13 101 13 [1,7,0,9,6,11,12,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284726 : Forces 13 101 13 [1,7,0,9,6,11,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195725 : Forces 13 101 12 [1,7,0,9,6,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284725⟩, True.intro⟩, True.intro⟩, step284726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284727 : Forces 13 101 13 [1,7,0,9,6,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284728 : Forces 13 101 13 [1,7,12,9,6,0,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284729 : Forces 13 101 13 [1,7,0,9,6,12,11,10,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284730 : Forces 13 101 13 [1,7,0,9,6,0,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195726 : Forces 13 101 12 [1,7,0,9,6,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284728⟩, True.intro⟩, True.intro⟩, step284729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195727 : Forces 13 101 12 [1,7,0,9,6,0,0,10,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122416 : Forces 13 101 11 [1,7,0,9,6,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195724⟩, True.intro⟩, True.intro⟩, step195725⟩, step195726⟩, True.intro⟩, True.intro⟩, step195727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122417 : Forces 13 101 11 [1,7,0,9,6,0,0,0,4,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66851 : Forces 13 101 10 [1,7,0,9,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122413⟩, True.intro⟩, True.intro⟩, step122414⟩, step122415⟩, step122416⟩, True.intro⟩, step122417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122418 : Forces 13 101 11 [1,7,0,0,6,9,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step195728 : Forces 13 101 12 [1,7,10,0,6,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195729 : Forces 13 101 12 [1,7,10,11,6,9,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step284731 : Forces 13 101 13 [1,7,10,0,6,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284732 : Forces 13 101 13 [1,7,10,12,6,9,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step366433 : Forces 13 101 14 [1,7,10,0,6,9,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366434 : Forces 13 101 14 [1,7,10,13,6,9,11,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step366435 : Forces 13 101 14 [1,7,10,0,6,9,11,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step284733 : Forces 13 101 13 [1,7,10,0,6,9,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284734 : Forces 13 101 13 [1,7,10,0,6,9,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195730 : Forces 13 101 12 [1,7,10,0,6,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284733⟩, True.intro⟩, step284734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195731 : Forces 13 101 12 [1,7,10,0,6,9,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195732 : Forces 13 101 12 [1,7,10,0,6,9,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122419 : Forces 13 101 11 [1,7,10,0,6,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195729⟩, True.intro⟩, True.intro⟩, step195730⟩, step195731⟩, True.intro⟩, step195732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195733 : Forces 13 101 12 [1,7,0,10,6,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195734 : Forces 13 101 12 [1,7,11,10,6,9,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step284735 : Forces 13 101 13 [1,7,0,10,6,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284736 : Forces 13 101 13 [1,7,12,10,6,9,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step284737 : Forces 13 101 13 [1,7,0,10,6,9,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284738 : Forces 13 101 13 [1,7,0,10,6,9,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195735 : Forces 13 101 12 [1,7,0,10,6,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284737⟩, True.intro⟩, step284738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195736 : Forces 13 101 12 [1,7,0,10,6,9,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195737 : Forces 13 101 12 [1,7,0,10,6,9,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122420 : Forces 13 101 11 [1,7,0,10,6,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195735⟩, step195736⟩, True.intro⟩, step195737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195738 : Forces 13 101 12 [1,7,0,0,6,9,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195739 : Forces 13 101 12 [1,7,11,0,6,9,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284739 : Forces 13 101 13 [1,7,0,11,6,9,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284740 : Forces 13 101 13 [1,7,12,11,6,9,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284741 : Forces 13 101 13 [1,7,0,11,6,9,10,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284742 : Forces 13 101 13 [1,7,0,11,6,9,10,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195740 : Forces 13 101 12 [1,7,0,11,6,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284741⟩, True.intro⟩, step284742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195741 : Forces 13 101 12 [1,7,0,0,6,9,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step195742 : Forces 13 101 12 [1,7,0,0,6,9,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122421 : Forces 13 101 11 [1,7,0,0,6,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195739⟩, step195740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195741⟩, True.intro⟩, step195742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195743 : Forces 13 101 12 [1,7,0,0,6,9,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step284743 : Forces 13 101 13 [1,7,11,0,6,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284744 : Forces 13 101 13 [1,7,11,12,6,9,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step366436 : Forces 13 101 14 [1,7,11,0,6,9,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366437 : Forces 13 101 14 [1,7,11,13,6,9,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step366438 : Forces 13 101 14 [1,7,11,0,6,9,12,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step284745 : Forces 13 101 13 [1,7,11,0,6,9,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284746 : Forces 13 101 13 [1,7,11,0,6,9,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195744 : Forces 13 101 12 [1,7,11,0,6,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284744⟩, True.intro⟩, True.intro⟩, step284745⟩, True.intro⟩, True.intro⟩, step284746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284747 : Forces 13 101 13 [1,7,0,11,6,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284748 : Forces 13 101 13 [1,7,12,11,6,9,0,10,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step284749 : Forces 13 101 13 [1,7,0,11,6,9,12,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step284750 : Forces 13 101 13 [1,7,0,11,6,9,0,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195745 : Forces 13 101 12 [1,7,0,11,6,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284749⟩, True.intro⟩, True.intro⟩, step284750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284751 : Forces 13 101 13 [1,7,0,0,6,9,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284752 : Forces 13 101 13 [1,7,12,0,6,9,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step284753 : Forces 13 101 13 [1,7,0,12,6,9,11,10,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284754 : Forces 13 101 13 [1,7,0,0,6,9,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195746 : Forces 13 101 12 [1,7,0,0,6,9,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284752⟩, step284753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195747 : Forces 13 101 12 [1,7,0,0,6,9,0,10,4,11,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122422 : Forces 13 101 11 [1,7,0,0,6,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195744⟩, step195745⟩, True.intro⟩, True.intro⟩, step195746⟩, True.intro⟩, True.intro⟩, step195747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122423 : Forces 13 101 11 [1,7,0,0,6,9,0,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66852 : Forces 13 101 10 [1,7,0,0,6,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122419⟩, step122420⟩, True.intro⟩, True.intro⟩, step122421⟩, step122422⟩, True.intro⟩, step122423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122424 : Forces 13 101 11 [1,7,0,0,6,0,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step195748 : Forces 13 101 12 [1,7,10,0,6,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195749 : Forces 13 101 12 [1,7,10,11,6,0,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step195750 : Forces 13 101 12 [1,7,10,0,6,11,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step284755 : Forces 13 101 13 [1,7,10,0,6,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284756 : Forces 13 101 13 [1,7,10,12,6,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step284757 : Forces 13 101 13 [1,7,10,0,6,12,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step284758 : Forces 13 101 13 [1,7,10,0,6,0,9,11,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195751 : Forces 13 101 12 [1,7,10,0,6,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284756⟩, True.intro⟩, step284757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195752 : Forces 13 101 12 [1,7,10,0,6,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122425 : Forces 13 101 11 [1,7,10,0,6,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195749⟩, True.intro⟩, step195750⟩, True.intro⟩, step195751⟩, True.intro⟩, step195752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195753 : Forces 13 101 12 [1,7,0,10,6,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284759 : Forces 13 101 13 [1,7,11,10,6,0,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284760 : Forces 13 101 13 [1,7,11,10,6,12,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284761 : Forces 13 101 13 [1,7,11,10,6,0,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284762 : Forces 13 101 13 [1,7,11,10,6,0,9,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step195754 : Forces 13 101 12 [1,7,11,10,6,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284760⟩, True.intro⟩, step284761⟩, True.intro⟩, step284762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284763 : Forces 13 101 13 [1,7,0,10,6,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284764 : Forces 13 101 13 [1,7,12,10,6,11,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step284765 : Forces 13 101 13 [1,7,0,10,6,11,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284766 : Forces 13 101 13 [1,7,0,10,6,11,9,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195755 : Forces 13 101 12 [1,7,0,10,6,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284765⟩, True.intro⟩, step284766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284767 : Forces 13 101 13 [1,7,0,10,6,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284768 : Forces 13 101 13 [1,7,12,10,6,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step366439 : Forces 13 101 14 [1,7,0,10,6,12,9,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366440 : Forces 13 101 14 [1,7,13,10,6,12,9,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step366441 : Forces 13 101 14 [1,7,0,10,6,12,9,11,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284769 : Forces 13 101 13 [1,7,0,10,6,12,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284770 : Forces 13 101 13 [1,7,0,10,6,0,9,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195756 : Forces 13 101 12 [1,7,0,10,6,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284768⟩, True.intro⟩, True.intro⟩, step284769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195757 : Forces 13 101 12 [1,7,0,10,6,0,9,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122426 : Forces 13 101 11 [1,7,0,10,6,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195754⟩, True.intro⟩, True.intro⟩, step195755⟩, True.intro⟩, step195756⟩, True.intro⟩, step195757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195758 : Forces 13 101 12 [1,7,0,0,6,10,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195759 : Forces 13 101 12 [1,7,11,0,6,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284771 : Forces 13 101 13 [1,7,0,11,6,10,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284772 : Forces 13 101 13 [1,7,12,11,6,10,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284773 : Forces 13 101 13 [1,7,0,11,6,10,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step284774 : Forces 13 101 13 [1,7,0,11,6,10,9,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195760 : Forces 13 101 12 [1,7,0,11,6,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284773⟩, True.intro⟩, step284774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284775 : Forces 13 101 13 [1,7,0,0,6,10,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284776 : Forces 13 101 13 [1,7,12,0,6,10,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step366442 : Forces 13 101 14 [1,7,0,12,6,10,9,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366443 : Forces 13 101 14 [1,7,13,12,6,10,9,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step366444 : Forces 13 101 14 [1,7,0,12,6,10,9,11,4,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step284777 : Forces 13 101 13 [1,7,0,12,6,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284778 : Forces 13 101 13 [1,7,0,0,6,10,9,11,4,12,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step195761 : Forces 13 101 12 [1,7,0,0,6,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284776⟩, step284777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195762 : Forces 13 101 12 [1,7,0,0,6,10,9,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122427 : Forces 13 101 11 [1,7,0,0,6,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195759⟩, step195760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195761⟩, True.intro⟩, step195762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195763 : Forces 13 101 12 [1,7,0,0,6,0,9,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step195764 : Forces 13 101 12 [1,7,11,0,6,0,9,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step284779 : Forces 13 101 13 [1,7,0,11,6,0,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284780 : Forces 13 101 13 [1,7,12,11,6,0,9,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step284781 : Forces 13 101 13 [1,7,0,11,6,12,9,10,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284782 : Forces 13 101 13 [1,7,0,11,6,0,9,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195765 : Forces 13 101 12 [1,7,0,11,6,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284780⟩, True.intro⟩, True.intro⟩, step284781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284783 : Forces 13 101 13 [1,7,0,0,6,11,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284784 : Forces 13 101 13 [1,7,12,0,6,11,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284785 : Forces 13 101 13 [1,7,0,12,6,11,9,10,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284786 : Forces 13 101 13 [1,7,0,0,6,11,9,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195766 : Forces 13 101 12 [1,7,0,0,6,11,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284784⟩, step284785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195767 : Forces 13 101 12 [1,7,0,0,6,0,9,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step122428 : Forces 13 101 11 [1,7,0,0,6,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195764⟩, step195765⟩, True.intro⟩, step195766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122429 : Forces 13 101 11 [1,7,0,0,6,0,9,0,4,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66853 : Forces 13 101 10 [1,7,0,0,6,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122425⟩, step122426⟩, True.intro⟩, step122427⟩, True.intro⟩, step122428⟩, True.intro⟩, step122429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122430 : Forces 13 101 11 [1,7,0,0,6,0,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step195768 : Forces 13 101 12 [1,7,10,0,6,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step195769 : Forces 13 101 12 [1,7,10,11,6,0,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step195770 : Forces 13 101 12 [1,7,10,0,6,11,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step284787 : Forces 13 101 13 [1,7,10,0,6,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284788 : Forces 13 101 13 [1,7,10,12,6,0,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step284789 : Forces 13 101 13 [1,7,10,0,6,12,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step284790 : Forces 13 101 13 [1,7,10,0,6,0,11,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195771 : Forces 13 101 12 [1,7,10,0,6,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284788⟩, True.intro⟩, step284789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195772 : Forces 13 101 12 [1,7,10,0,6,0,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122431 : Forces 13 101 11 [1,7,10,0,6,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195769⟩, True.intro⟩, step195770⟩, step195771⟩, True.intro⟩, True.intro⟩, step195772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195773 : Forces 13 101 12 [1,7,0,10,6,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195774 : Forces 13 101 12 [1,7,11,10,6,0,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x32629231482699062873103186),(278,p 0x19314918a4134473143188)] ?_
  decide +kernel

theorem step284791 : Forces 13 101 13 [1,7,0,10,6,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284792 : Forces 13 101 13 [1,7,12,10,6,11,0,9,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step284793 : Forces 13 101 13 [1,7,0,10,6,11,12,9,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284794 : Forces 13 101 13 [1,7,0,10,6,11,0,9,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195775 : Forces 13 101 12 [1,7,0,10,6,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284793⟩, True.intro⟩, True.intro⟩, step284794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284795 : Forces 13 101 13 [1,7,0,10,6,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284796 : Forces 13 101 13 [1,7,12,10,6,0,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step284797 : Forces 13 101 13 [1,7,0,10,6,12,11,9,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284798 : Forces 13 101 13 [1,7,0,10,6,0,11,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195776 : Forces 13 101 12 [1,7,0,10,6,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284796⟩, True.intro⟩, True.intro⟩, step284797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195777 : Forces 13 101 12 [1,7,0,10,6,0,0,9,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122432 : Forces 13 101 11 [1,7,0,10,6,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195774⟩, True.intro⟩, True.intro⟩, step195775⟩, step195776⟩, True.intro⟩, True.intro⟩, step195777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195778 : Forces 13 101 12 [1,7,0,0,6,10,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step284799 : Forces 13 101 13 [1,7,11,0,6,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284800 : Forces 13 101 13 [1,7,11,12,6,10,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step412864 : Forces 13 101 15 [1,7,11,0,6,10,12,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412865 : Forces 13 101 15 [1,7,11,14,6,10,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412866 : Forces 13 101 15 [1,7,11,0,6,10,12,9,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366445 : Forces 13 101 14 [1,7,11,0,6,10,12,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284801 : Forces 13 101 13 [1,7,11,0,6,10,12,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366445
  decide +kernel

theorem step284802 : Forces 13 101 13 [1,7,11,0,6,10,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195779 : Forces 13 101 12 [1,7,11,0,6,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284800⟩, True.intro⟩, True.intro⟩, step284801⟩, True.intro⟩, True.intro⟩, step284802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284803 : Forces 13 101 13 [1,7,0,11,6,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284804 : Forces 13 101 13 [1,7,12,11,6,10,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step284805 : Forces 13 101 13 [1,7,0,11,6,10,12,9,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step284806 : Forces 13 101 13 [1,7,0,11,6,10,0,9,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195780 : Forces 13 101 12 [1,7,0,11,6,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284805⟩, True.intro⟩, True.intro⟩, step284806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284807 : Forces 13 101 13 [1,7,0,0,6,10,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284808 : Forces 13 101 13 [1,7,12,0,6,10,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step284809 : Forces 13 101 13 [1,7,0,12,6,10,11,9,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step284810 : Forces 13 101 13 [1,7,0,0,6,10,11,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195781 : Forces 13 101 12 [1,7,0,0,6,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284808⟩, step284809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195782 : Forces 13 101 12 [1,7,0,0,6,10,0,9,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122433 : Forces 13 101 11 [1,7,0,0,6,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195779⟩, step195780⟩, True.intro⟩, True.intro⟩, step195781⟩, True.intro⟩, True.intro⟩, step195782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195783 : Forces 13 101 12 [1,7,0,0,6,0,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step195784 : Forces 13 101 12 [1,7,11,0,6,0,10,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step284811 : Forces 13 101 13 [1,7,0,11,6,0,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284812 : Forces 13 101 13 [1,7,12,11,6,0,10,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step284813 : Forces 13 101 13 [1,7,0,11,6,12,10,9,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284814 : Forces 13 101 13 [1,7,0,11,6,0,10,9,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195785 : Forces 13 101 12 [1,7,0,11,6,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284812⟩, True.intro⟩, True.intro⟩, step284813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284815 : Forces 13 101 13 [1,7,0,0,6,11,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284816 : Forces 13 101 13 [1,7,12,0,6,11,10,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284817 : Forces 13 101 13 [1,7,0,12,6,11,10,9,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step284818 : Forces 13 101 13 [1,7,0,0,6,11,10,9,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195786 : Forces 13 101 12 [1,7,0,0,6,11,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284816⟩, step284817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195787 : Forces 13 101 12 [1,7,0,0,6,0,10,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122434 : Forces 13 101 11 [1,7,0,0,6,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195784⟩, step195785⟩, True.intro⟩, step195786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122435 : Forces 13 101 11 [1,7,0,0,6,0,0,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step66854 : Forces 13 101 10 [1,7,0,0,6,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122431⟩, step122432⟩, True.intro⟩, step122433⟩, step122434⟩, True.intro⟩, True.intro⟩, step122435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66855 : Forces 13 101 10 [1,7,0,0,6,0,0,0,4,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step31574 : Forces 13 101 9 [1,7,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66850⟩, step66851⟩, True.intro⟩, step66852⟩, step66853⟩, step66854⟩, True.intro⟩, step66855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14276 : Forces 13 101 8 [1,7,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31574
  decide +kernel

end Pure13L101
