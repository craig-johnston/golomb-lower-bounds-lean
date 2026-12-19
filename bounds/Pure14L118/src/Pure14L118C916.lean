import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21603 : Forces 14 118 10 [1,6,8,0,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a278c41852082902),(2,p 0x1b6ca524aa689e68841842082102),(2,p 0x6ca5289a279a2108)] ?_
  decide +kernel

theorem step21604 : Forces 14 118 10 [1,6,8,9,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a925d54cf1ca40c51852882942),(1,p 0xdb66a925554cf18a40a51852882942),(2,p 0x1b54a5249a679a2948)] ?_
  decide +kernel

theorem step40224 : Forces 14 118 11 [1,6,8,0,9,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step40225 : Forces 14 118 11 [1,6,8,10,9,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step77063 : Forces 14 118 12 [1,6,8,0,9,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77064 : Forces 14 118 12 [1,6,8,11,9,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step124974 : Forces 14 118 13 [1,6,8,0,9,10,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step124975 : Forces 14 118 13 [1,6,8,12,9,10,11,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step156800 : Forces 14 118 14 [1,6,8,0,9,10,11,12,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156801 : Forces 14 118 14 [1,6,8,13,9,10,11,12,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step186738 : Forces 14 118 19 [1,6,8,0,9,10,11,12,4,13,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186739 : Forces 14 118 19 [1,6,8,18,9,10,11,12,4,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step186740 : Forces 14 118 19 [1,6,8,0,9,10,11,12,4,13,18,3,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step186231 : Forces 14 118 18 [1,6,8,0,9,10,11,12,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step186738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184382 : Forces 14 118 17 [1,6,8,0,9,10,11,12,4,13,0,3,2] [] Required := by
  refine advance 8 10 ?_ step186231
  decide +kernel

theorem step179931 : Forces 14 118 16 [1,6,8,0,9,10,11,12,4,13,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184382
  decide +kernel

theorem step171876 : Forces 14 118 15 [1,6,8,0,9,10,11,12,4,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179931
  decide +kernel

theorem step156802 : Forces 14 118 14 [1,6,8,0,9,10,11,12,4,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171876
  decide +kernel

theorem step156803 : Forces 14 118 14 [1,6,8,0,9,10,11,12,4,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124976 : Forces 14 118 13 [1,6,8,0,9,10,11,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156802⟩, step156803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156804 : Forces 14 118 14 [1,6,8,0,9,10,11,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156805 : Forces 14 118 14 [1,6,8,13,9,10,11,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186741 : Forces 14 118 19 [1,6,8,0,9,10,11,13,4,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186851 : Forces 14 118 21 [1,6,8,18,9,10,11,13,4,12,0,3,2] [20] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad0),(2,p 0x366ad4),(2,p 0x6ad6)] ?_
  decide +kernel

theorem step186852 : Forces 14 118 21 [1,6,8,18,9,10,11,13,4,12,20,3,2] [] Required := by
  refine collision 3 6 9 13 37 ?_
  decide +kernel

theorem step186828 : Forces 14 118 20 [1,6,8,18,9,10,11,13,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186742 : Forces 14 118 19 [1,6,8,18,9,10,11,13,4,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186828
  decide +kernel

theorem step186743 : Forces 14 118 19 [1,6,8,0,9,10,11,13,4,12,18,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step186232 : Forces 14 118 18 [1,6,8,0,9,10,11,13,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184383 : Forces 14 118 17 [1,6,8,0,9,10,11,13,4,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186232
  decide +kernel

theorem step179932 : Forces 14 118 16 [1,6,8,0,9,10,11,13,4,12,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184383
  decide +kernel

theorem step171877 : Forces 14 118 15 [1,6,8,0,9,10,11,13,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179932
  decide +kernel

theorem step156806 : Forces 14 118 14 [1,6,8,0,9,10,11,13,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171877
  decide +kernel

theorem step156807 : Forces 14 118 14 [1,6,8,0,9,10,11,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step124977 : Forces 14 118 13 [1,6,8,0,9,10,11,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step156804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156806⟩, True.intro⟩, True.intro⟩, step156807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124978 : Forces 14 118 13 [1,6,8,0,9,10,11,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77065 : Forces 14 118 12 [1,6,8,0,9,10,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step124974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124976⟩, True.intro⟩, step124977⟩, step124978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77066 : Forces 14 118 12 [1,6,8,0,9,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77067 : Forces 14 118 12 [1,6,8,0,9,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77068 : Forces 14 118 12 [1,6,8,0,9,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40226 : Forces 14 118 11 [1,6,8,0,9,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77064⟩, True.intro⟩, True.intro⟩, step77065⟩, step77066⟩, True.intro⟩, step77067⟩, step77068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77069 : Forces 14 118 12 [1,6,8,0,9,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77070 : Forces 14 118 12 [1,6,8,11,9,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step124979 : Forces 14 118 13 [1,6,8,0,9,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step124980 : Forces 14 118 13 [1,6,8,12,9,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step156808 : Forces 14 118 14 [1,6,8,0,9,11,10,12,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156809 : Forces 14 118 14 [1,6,8,13,9,11,10,12,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step186744 : Forces 14 118 19 [1,6,8,0,9,11,10,12,4,13,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186745 : Forces 14 118 19 [1,6,8,18,9,11,10,12,4,13,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step186746 : Forces 14 118 19 [1,6,8,0,9,11,10,12,4,13,18,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step186233 : Forces 14 118 18 [1,6,8,0,9,11,10,12,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step186744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184384 : Forces 14 118 17 [1,6,8,0,9,11,10,12,4,13,0,3,2] [] Required := by
  refine advance 8 10 ?_ step186233
  decide +kernel

theorem step179933 : Forces 14 118 16 [1,6,8,0,9,11,10,12,4,13,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184384
  decide +kernel

theorem step171878 : Forces 14 118 15 [1,6,8,0,9,11,10,12,4,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179933
  decide +kernel

theorem step156810 : Forces 14 118 14 [1,6,8,0,9,11,10,12,4,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171878
  decide +kernel

theorem step156811 : Forces 14 118 14 [1,6,8,0,9,11,10,12,4,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124981 : Forces 14 118 13 [1,6,8,0,9,11,10,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156810⟩, step156811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156812 : Forces 14 118 14 [1,6,8,0,9,11,10,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156813 : Forces 14 118 14 [1,6,8,13,9,11,10,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186747 : Forces 14 118 19 [1,6,8,0,9,11,10,13,4,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186748 : Forces 14 118 19 [1,6,8,18,9,11,10,13,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step186749 : Forces 14 118 19 [1,6,8,0,9,11,10,13,4,12,18,3,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step186234 : Forces 14 118 18 [1,6,8,0,9,11,10,13,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184385 : Forces 14 118 17 [1,6,8,0,9,11,10,13,4,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186234
  decide +kernel

theorem step179934 : Forces 14 118 16 [1,6,8,0,9,11,10,13,4,12,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184385
  decide +kernel

theorem step171879 : Forces 14 118 15 [1,6,8,0,9,11,10,13,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179934
  decide +kernel

theorem step156814 : Forces 14 118 14 [1,6,8,0,9,11,10,13,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171879
  decide +kernel

theorem step156815 : Forces 14 118 14 [1,6,8,0,9,11,10,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step124982 : Forces 14 118 13 [1,6,8,0,9,11,10,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step156812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156814⟩, True.intro⟩, True.intro⟩, step156815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124983 : Forces 14 118 13 [1,6,8,0,9,11,10,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77071 : Forces 14 118 12 [1,6,8,0,9,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step124979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124981⟩, True.intro⟩, step124982⟩, step124983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77072 : Forces 14 118 12 [1,6,8,0,9,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77073 : Forces 14 118 12 [1,6,8,0,9,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77074 : Forces 14 118 12 [1,6,8,0,9,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40227 : Forces 14 118 11 [1,6,8,0,9,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77070⟩, True.intro⟩, step77071⟩, True.intro⟩, step77072⟩, True.intro⟩, step77073⟩, step77074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40228 : Forces 14 118 11 [1,6,8,0,9,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step40229 : Forces 14 118 11 [1,6,8,0,9,0,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40230 : Forces 14 118 11 [1,6,8,0,9,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21605 : Forces 14 118 10 [1,6,8,0,9,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40225⟩, True.intro⟩, step40226⟩, step40227⟩, step40228⟩, True.intro⟩, step40229⟩, step40230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40231 : Forces 14 118 11 [1,6,8,0,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step40232 : Forces 14 118 11 [1,6,8,10,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6db35492aa92730f18a40c51852882942),(333,p 0xdaa52925531ce61a2948),(1000,p 0xdaa52924d11ce61a2948),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step77075 : Forces 14 118 12 [1,6,8,0,10,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77076 : Forces 14 118 12 [1,6,8,11,10,9,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step124984 : Forces 14 118 13 [1,6,8,0,10,9,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step124985 : Forces 14 118 13 [1,6,8,12,10,9,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step156816 : Forces 14 118 14 [1,6,8,0,10,9,11,12,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156817 : Forces 14 118 14 [1,6,8,13,10,9,11,12,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step156818 : Forces 14 118 14 [1,6,8,0,10,9,11,12,4,13,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step156819 : Forces 14 118 14 [1,6,8,0,10,9,11,12,4,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124986 : Forces 14 118 13 [1,6,8,0,10,9,11,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156818⟩, step156819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156820 : Forces 14 118 14 [1,6,8,0,10,9,11,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156821 : Forces 14 118 14 [1,6,8,13,10,9,11,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step156822 : Forces 14 118 14 [1,6,8,0,10,9,11,13,4,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step156823 : Forces 14 118 14 [1,6,8,0,10,9,11,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step124987 : Forces 14 118 13 [1,6,8,0,10,9,11,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step156820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156822⟩, True.intro⟩, True.intro⟩, step156823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124988 : Forces 14 118 13 [1,6,8,0,10,9,11,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77077 : Forces 14 118 12 [1,6,8,0,10,9,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step124984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124986⟩, True.intro⟩, step124987⟩, step124988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77078 : Forces 14 118 12 [1,6,8,0,10,9,0,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77079 : Forces 14 118 12 [1,6,8,0,10,9,0,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77080 : Forces 14 118 12 [1,6,8,0,10,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40233 : Forces 14 118 11 [1,6,8,0,10,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77076⟩, True.intro⟩, True.intro⟩, step77077⟩, step77078⟩, True.intro⟩, step77079⟩, step77080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77081 : Forces 14 118 12 [1,6,8,0,0,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step77082 : Forces 14 118 12 [1,6,8,11,0,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step124989 : Forces 14 118 13 [1,6,8,0,11,9,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step124990 : Forces 14 118 13 [1,6,8,12,11,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step156824 : Forces 14 118 14 [1,6,8,0,11,9,10,12,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156825 : Forces 14 118 14 [1,6,8,13,11,9,10,12,4,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0x6db354918a40a51c528c),(1739,p 0xdaa5292)] ?_
  decide +kernel

theorem step156826 : Forces 14 118 14 [1,6,8,0,11,9,10,12,4,13,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step156827 : Forces 14 118 14 [1,6,8,0,11,9,10,12,4,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124991 : Forces 14 118 13 [1,6,8,0,11,9,10,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156826⟩, step156827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156828 : Forces 14 118 14 [1,6,8,0,11,9,10,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156829 : Forces 14 118 14 [1,6,8,13,11,9,10,0,4,12,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step156830 : Forces 14 118 14 [1,6,8,0,11,9,10,13,4,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step156831 : Forces 14 118 14 [1,6,8,0,11,9,10,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step124992 : Forces 14 118 13 [1,6,8,0,11,9,10,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step156828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156830⟩, True.intro⟩, True.intro⟩, step156831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124993 : Forces 14 118 13 [1,6,8,0,11,9,10,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77083 : Forces 14 118 12 [1,6,8,0,11,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step124989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124991⟩, True.intro⟩, step124992⟩, step124993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77084 : Forces 14 118 12 [1,6,8,0,0,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77085 : Forces 14 118 12 [1,6,8,0,0,9,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77086 : Forces 14 118 12 [1,6,8,0,0,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40234 : Forces 14 118 11 [1,6,8,0,0,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77082⟩, step77083⟩, True.intro⟩, True.intro⟩, step77084⟩, True.intro⟩, step77085⟩, step77086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40235 : Forces 14 118 11 [1,6,8,0,0,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step40236 : Forces 14 118 11 [1,6,8,0,0,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40237 : Forces 14 118 11 [1,6,8,0,0,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21606 : Forces 14 118 10 [1,6,8,0,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40232⟩, step40233⟩, True.intro⟩, step40234⟩, step40235⟩, True.intro⟩, step40236⟩, step40237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40238 : Forces 14 118 11 [1,6,8,0,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step40239 : Forces 14 118 11 [1,6,8,10,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77087 : Forces 14 118 12 [1,6,8,0,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77088 : Forces 14 118 12 [1,6,8,11,10,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step124994 : Forces 14 118 13 [1,6,8,0,10,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step124995 : Forces 14 118 13 [1,6,8,12,10,11,9,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step124996 : Forces 14 118 13 [1,6,8,0,10,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step156832 : Forces 14 118 14 [1,6,8,0,10,11,9,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156833 : Forces 14 118 14 [1,6,8,13,10,11,9,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186750 : Forces 14 118 19 [1,6,8,0,10,11,9,13,4,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186751 : Forces 14 118 19 [1,6,8,18,10,11,9,13,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step186752 : Forces 14 118 19 [1,6,8,0,10,11,9,13,4,12,18,3,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step186235 : Forces 14 118 18 [1,6,8,0,10,11,9,13,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184386 : Forces 14 118 17 [1,6,8,0,10,11,9,13,4,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186235
  decide +kernel

theorem step179935 : Forces 14 118 16 [1,6,8,0,10,11,9,13,4,12,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184386
  decide +kernel

theorem step171880 : Forces 14 118 15 [1,6,8,0,10,11,9,13,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179935
  decide +kernel

theorem step156834 : Forces 14 118 14 [1,6,8,0,10,11,9,13,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171880
  decide +kernel

theorem step156835 : Forces 14 118 14 [1,6,8,0,10,11,9,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step124997 : Forces 14 118 13 [1,6,8,0,10,11,9,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step156832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156834⟩, True.intro⟩, True.intro⟩, step156835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124998 : Forces 14 118 13 [1,6,8,0,10,11,9,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77089 : Forces 14 118 12 [1,6,8,0,10,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step124994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124996⟩, True.intro⟩, step124997⟩, step124998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77090 : Forces 14 118 12 [1,6,8,0,10,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77091 : Forces 14 118 12 [1,6,8,0,10,0,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77092 : Forces 14 118 12 [1,6,8,0,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40240 : Forces 14 118 11 [1,6,8,0,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77088⟩, True.intro⟩, step77089⟩, True.intro⟩, step77090⟩, True.intro⟩, step77091⟩, step77092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77093 : Forces 14 118 12 [1,6,8,0,0,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step77094 : Forces 14 118 12 [1,6,8,11,0,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step124999 : Forces 14 118 13 [1,6,8,0,11,10,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125000 : Forces 14 118 13 [1,6,8,12,11,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step125001 : Forces 14 118 13 [1,6,8,0,11,10,9,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step156836 : Forces 14 118 14 [1,6,8,0,11,10,9,0,4,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156837 : Forces 14 118 14 [1,6,8,13,11,10,9,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step186753 : Forces 14 118 19 [1,6,8,0,11,10,9,13,4,12,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186754 : Forces 14 118 19 [1,6,8,18,11,10,9,13,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step186755 : Forces 14 118 19 [1,6,8,0,11,10,9,13,4,12,18,3,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step186236 : Forces 14 118 18 [1,6,8,0,11,10,9,13,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step186753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184387 : Forces 14 118 17 [1,6,8,0,11,10,9,13,4,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186236
  decide +kernel

theorem step179936 : Forces 14 118 16 [1,6,8,0,11,10,9,13,4,12,0,3,2] [] Required := by
  refine advance 8 10 ?_ step184387
  decide +kernel

theorem step171881 : Forces 14 118 15 [1,6,8,0,11,10,9,13,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179936
  decide +kernel

theorem step156838 : Forces 14 118 14 [1,6,8,0,11,10,9,13,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171881
  decide +kernel

theorem step156839 : Forces 14 118 14 [1,6,8,0,11,10,9,0,4,12,13,3,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step125002 : Forces 14 118 13 [1,6,8,0,11,10,9,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step156836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156838⟩, True.intro⟩, True.intro⟩, step156839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125003 : Forces 14 118 13 [1,6,8,0,11,10,9,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77095 : Forces 14 118 12 [1,6,8,0,11,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step124999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125001⟩, True.intro⟩, step125002⟩, step125003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77096 : Forces 14 118 12 [1,6,8,0,0,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step77097 : Forces 14 118 12 [1,6,8,0,0,10,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77098 : Forces 14 118 12 [1,6,8,0,0,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40241 : Forces 14 118 11 [1,6,8,0,0,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77094⟩, step77095⟩, True.intro⟩, True.intro⟩, step77096⟩, True.intro⟩, step77097⟩, step77098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40242 : Forces 14 118 11 [1,6,8,0,0,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step40243 : Forces 14 118 11 [1,6,8,0,0,0,9,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40244 : Forces 14 118 11 [1,6,8,0,0,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21607 : Forces 14 118 10 [1,6,8,0,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40239⟩, step40240⟩, step40241⟩, True.intro⟩, step40242⟩, True.intro⟩, step40243⟩, step40244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40245 : Forces 14 118 11 [1,6,8,0,0,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step40246 : Forces 14 118 11 [1,6,8,10,0,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 9 [(2,p 0xdaa529229482679a2948),(1,p 0x6d529491e69a2948)] ?_
  decide +kernel

theorem step77099 : Forces 14 118 12 [1,6,8,0,10,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step77100 : Forces 14 118 12 [1,6,8,11,10,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0xdb66a9235482a99262863103186),(555,p 0x36a94a48a52099e318a),(556,p 0x1b54a52499e318a)] ?_
  decide +kernel

theorem step125004 : Forces 14 118 13 [1,6,8,0,10,11,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125005 : Forces 14 118 13 [1,6,8,12,10,11,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5246a9054939841ca),(1458,p 0xdaa529229482639cc),(208,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step125006 : Forces 14 118 13 [1,6,8,0,10,11,12,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125007 : Forces 14 118 13 [1,6,8,0,10,11,0,9,4,12,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step125008 : Forces 14 118 13 [1,6,8,0,10,11,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77101 : Forces 14 118 12 [1,6,8,0,10,11,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125005⟩, True.intro⟩, True.intro⟩, step125006⟩, True.intro⟩, True.intro⟩, step125007⟩, step125008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77102 : Forces 14 118 12 [1,6,8,0,10,0,11,9,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a40f18c5162106)] ?_
  decide +kernel

theorem step77103 : Forces 14 118 12 [1,6,8,0,10,0,0,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77104 : Forces 14 118 12 [1,6,8,0,10,0,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40247 : Forces 14 118 11 [1,6,8,0,10,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77100⟩, True.intro⟩, step77101⟩, step77102⟩, True.intro⟩, True.intro⟩, step77103⟩, step77104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77105 : Forces 14 118 12 [1,6,8,0,0,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step77106 : Forces 14 118 12 [1,6,8,11,0,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 4999 [(185,p 0x36d9aa48d520a92731118a40c51852882942),(741,p 0x6d5294914a4131ce61a2948),(185,p 0xdaa529220e71a2948)] ?_
  decide +kernel

theorem step125009 : Forces 14 118 13 [1,6,8,0,11,10,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125010 : Forces 14 118 13 [1,6,8,12,11,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step125011 : Forces 14 118 13 [1,6,8,0,11,10,12,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125012 : Forces 14 118 13 [1,6,8,0,11,10,0,9,4,12,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step125013 : Forces 14 118 13 [1,6,8,0,11,10,0,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step77107 : Forces 14 118 12 [1,6,8,0,11,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125010⟩, True.intro⟩, True.intro⟩, step125011⟩, True.intro⟩, True.intro⟩, step125012⟩, step125013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77108 : Forces 14 118 12 [1,6,8,0,0,10,11,9,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229481a58841842082102),(2,p 0x36a94a48a5206922106)] ?_
  decide +kernel

theorem step77109 : Forces 14 118 12 [1,6,8,0,0,10,0,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step77110 : Forces 14 118 12 [1,6,8,0,0,10,0,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40248 : Forces 14 118 11 [1,6,8,0,0,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77106⟩, step77107⟩, True.intro⟩, step77108⟩, True.intro⟩, True.intro⟩, step77109⟩, step77110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40249 : Forces 14 118 11 [1,6,8,0,0,0,10,9,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d529491e5922106),(3334,p 0xa5286962108)] ?_
  decide +kernel

theorem step40250 : Forces 14 118 11 [1,6,8,0,0,0,0,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40251 : Forces 14 118 11 [1,6,8,0,0,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21608 : Forces 14 118 10 [1,6,8,0,0,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40246⟩, step40247⟩, step40248⟩, step40249⟩, True.intro⟩, True.intro⟩, step40250⟩, step40251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21609 : Forces 14 118 10 [1,6,8,0,0,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4aaa99e68a41852082902),(1,p 0x2279a294a)] ?_
  decide +kernel

theorem step21610 : Forces 14 118 10 [1,6,8,0,0,0,0,0,4,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step11596 : Forces 14 118 9 [1,6,8,0,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21604⟩, step21605⟩, step21606⟩, step21607⟩, step21608⟩, True.intro⟩, step21609⟩, step21610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21611 : Forces 14 118 10 [1,6,0,8,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step21612 : Forces 14 118 10 [1,6,9,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a925d54cf1ca40c51852882942),(1,p 0xdb66a925554cf18a40a51852882942),(2,p 0x1b54a5249a679a2948)] ?_
  decide +kernel

end Pure14L118
