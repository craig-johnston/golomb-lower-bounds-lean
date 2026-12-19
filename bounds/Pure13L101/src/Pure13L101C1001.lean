import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131788 : Forces 13 101 11 [1,3,9,0,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step207323 : Forces 13 101 12 [1,3,9,10,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step207324 : Forces 13 101 12 [1,3,9,10,11,6,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step416959 : Forces 13 101 15 [1,3,9,10,0,6,11,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437708 : Forces 13 101 16 [1,3,9,10,14,6,11,0,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437709 : Forces 13 101 16 [1,3,9,10,14,6,11,15,8,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step437710 : Forces 13 101 16 [1,3,9,10,14,6,11,0,8,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step416960 : Forces 13 101 15 [1,3,9,10,14,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step437708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437709⟩, True.intro⟩, step437710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416961 : Forces 13 101 15 [1,3,9,10,0,6,11,14,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step416962 : Forces 13 101 15 [1,3,9,10,0,6,11,0,8,14,5,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step375045 : Forces 13 101 14 [1,3,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step416959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416960⟩, True.intro⟩, True.intro⟩, step416961⟩, True.intro⟩, step416962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299066 : Forces 13 101 13 [1,3,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375045
  decide +kernel

theorem step207325 : Forces 13 101 12 [1,3,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299066
  decide +kernel

theorem step207326 : Forces 13 101 12 [1,3,9,10,0,6,0,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207327 : Forces 13 101 12 [1,3,9,10,0,6,0,0,8,11,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step131789 : Forces 13 101 11 [1,3,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207324⟩, True.intro⟩, step207325⟩, step207326⟩, True.intro⟩, step207327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131790 : Forces 13 101 11 [1,3,9,0,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step131791 : Forces 13 101 11 [1,3,9,0,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step207328 : Forces 13 101 12 [1,3,9,0,0,6,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step416963 : Forces 13 101 15 [1,3,9,11,0,6,0,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step416964 : Forces 13 101 15 [1,3,9,11,14,6,0,10,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step416965 : Forces 13 101 15 [1,3,9,11,0,6,14,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step416966 : Forces 13 101 15 [1,3,9,11,0,6,0,10,8,14,5,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a2948)] ?_
  decide +kernel

theorem step375046 : Forces 13 101 14 [1,3,9,11,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step416963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416964⟩, True.intro⟩, step416965⟩, True.intro⟩, True.intro⟩, step416966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299067 : Forces 13 101 13 [1,3,9,11,0,6,0,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375046
  decide +kernel

theorem step207329 : Forces 13 101 12 [1,3,9,11,0,6,0,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299067
  decide +kernel

theorem step416967 : Forces 13 101 15 [1,3,9,0,11,6,0,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437711 : Forces 13 101 16 [1,3,9,14,11,6,0,10,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437712 : Forces 13 101 16 [1,3,9,14,11,6,15,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step437713 : Forces 13 101 16 [1,3,9,14,11,6,0,10,8,15,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step416968 : Forces 13 101 15 [1,3,9,14,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step437711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437712⟩, True.intro⟩, True.intro⟩, step437713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437714 : Forces 13 101 16 [1,3,9,0,11,6,14,10,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437715 : Forces 13 101 16 [1,3,9,15,11,6,14,10,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437716 : Forces 13 101 16 [1,3,9,0,11,6,14,10,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step416969 : Forces 13 101 15 [1,3,9,0,11,6,14,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step437714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437717 : Forces 13 101 16 [1,3,9,0,11,6,0,10,8,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437718 : Forces 13 101 16 [1,3,9,15,11,6,0,10,8,14,5,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step437719 : Forces 13 101 16 [1,3,9,0,11,6,15,10,8,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step416970 : Forces 13 101 15 [1,3,9,0,11,6,0,10,8,14,5,2] [] Required := by
  refine splitGap ?_ step437717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437718⟩, True.intro⟩, True.intro⟩, step437719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375047 : Forces 13 101 14 [1,3,9,0,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step416967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416968⟩, True.intro⟩, True.intro⟩, step416969⟩, True.intro⟩, True.intro⟩, step416970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299068 : Forces 13 101 13 [1,3,9,0,11,6,0,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375047
  decide +kernel

theorem step207330 : Forces 13 101 12 [1,3,9,0,11,6,0,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299068
  decide +kernel

theorem step416971 : Forces 13 101 15 [1,3,9,0,0,6,11,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step416972 : Forces 13 101 15 [1,3,9,14,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step437720 : Forces 13 101 16 [1,3,9,0,14,6,11,10,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437721 : Forces 13 101 16 [1,3,9,15,14,6,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step437722 : Forces 13 101 16 [1,3,9,0,14,6,11,10,8,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step416973 : Forces 13 101 15 [1,3,9,0,14,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step437720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416974 : Forces 13 101 15 [1,3,9,0,0,6,11,10,8,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step375048 : Forces 13 101 14 [1,3,9,0,0,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step416971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416972⟩, step416973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299069 : Forces 13 101 13 [1,3,9,0,0,6,11,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375048
  decide +kernel

theorem step207331 : Forces 13 101 12 [1,3,9,0,0,6,11,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step299069
  decide +kernel

theorem step207332 : Forces 13 101 12 [1,3,9,0,0,6,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131792 : Forces 13 101 11 [1,3,9,0,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207329⟩, step207330⟩, True.intro⟩, step207331⟩, True.intro⟩, True.intro⟩, step207332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131793 : Forces 13 101 11 [1,3,9,0,0,6,0,0,8,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step72573 : Forces 13 101 10 [1,3,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131789⟩, step131790⟩, True.intro⟩, step131791⟩, step131792⟩, True.intro⟩, step131793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131794 : Forces 13 101 11 [1,3,0,9,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207333 : Forces 13 101 12 [1,3,10,9,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step299070 : Forces 13 101 13 [1,3,10,9,11,6,0,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step299071 : Forces 13 101 13 [1,3,10,9,11,6,12,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step299072 : Forces 13 101 13 [1,3,10,9,11,6,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299073 : Forces 13 101 13 [1,3,10,9,11,6,0,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207334 : Forces 13 101 12 [1,3,10,9,11,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299071⟩, step299072⟩, True.intro⟩, step299073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299074 : Forces 13 101 13 [1,3,10,9,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437723 : Forces 13 101 16 [1,3,10,9,12,6,11,0,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437724 : Forces 13 101 16 [1,3,10,9,12,6,11,15,8,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step437725 : Forces 13 101 16 [1,3,10,9,12,6,11,0,8,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step416975 : Forces 13 101 15 [1,3,10,9,12,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step437723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437724⟩, True.intro⟩, step437725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375049 : Forces 13 101 14 [1,3,10,9,12,6,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416975
  decide +kernel

theorem step299075 : Forces 13 101 13 [1,3,10,9,12,6,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375049
  decide +kernel

theorem step299076 : Forces 13 101 13 [1,3,10,9,0,6,11,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step299077 : Forces 13 101 13 [1,3,10,9,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207335 : Forces 13 101 12 [1,3,10,9,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299075⟩, True.intro⟩, True.intro⟩, step299076⟩, True.intro⟩, step299077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207336 : Forces 13 101 12 [1,3,10,9,0,6,0,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207337 : Forces 13 101 12 [1,3,10,9,0,6,0,0,8,11,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step131795 : Forces 13 101 11 [1,3,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207334⟩, True.intro⟩, step207335⟩, step207336⟩, True.intro⟩, step207337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207338 : Forces 13 101 12 [1,3,0,9,10,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step299078 : Forces 13 101 13 [1,3,11,9,10,6,0,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step299079 : Forces 13 101 13 [1,3,11,9,10,6,12,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step299080 : Forces 13 101 13 [1,3,11,9,10,6,0,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299081 : Forces 13 101 13 [1,3,11,9,10,6,0,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207339 : Forces 13 101 12 [1,3,11,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299079⟩, step299080⟩, True.intro⟩, step299081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299082 : Forces 13 101 13 [1,3,0,9,10,6,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299083 : Forces 13 101 13 [1,3,12,9,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step375050 : Forces 13 101 14 [1,3,0,9,10,6,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375051 : Forces 13 101 14 [1,3,13,9,10,6,11,12,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step375052 : Forces 13 101 14 [1,3,0,9,10,6,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299084 : Forces 13 101 13 [1,3,0,9,10,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step375050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299085 : Forces 13 101 13 [1,3,0,9,10,6,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207340 : Forces 13 101 12 [1,3,0,9,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299084⟩, True.intro⟩, step299085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207341 : Forces 13 101 12 [1,3,0,9,10,6,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207342 : Forces 13 101 12 [1,3,0,9,10,6,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131796 : Forces 13 101 11 [1,3,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207340⟩, step207341⟩, True.intro⟩, step207342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207343 : Forces 13 101 12 [1,3,0,9,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step299086 : Forces 13 101 13 [1,3,11,9,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step375053 : Forces 13 101 14 [1,3,11,9,12,6,10,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375054 : Forces 13 101 14 [1,3,11,9,12,6,10,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step375055 : Forces 13 101 14 [1,3,11,9,12,6,10,0,8,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step299087 : Forces 13 101 13 [1,3,11,9,12,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step375053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375054⟩, True.intro⟩, step375055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299088 : Forces 13 101 13 [1,3,11,9,0,6,10,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299089 : Forces 13 101 13 [1,3,11,9,0,6,10,0,8,12,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step207344 : Forces 13 101 12 [1,3,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299087⟩, True.intro⟩, True.intro⟩, step299088⟩, True.intro⟩, step299089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299090 : Forces 13 101 13 [1,3,0,9,11,6,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299091 : Forces 13 101 13 [1,3,12,9,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299092 : Forces 13 101 13 [1,3,0,9,11,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299093 : Forces 13 101 13 [1,3,0,9,11,6,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207345 : Forces 13 101 12 [1,3,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299092⟩, True.intro⟩, step299093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299094 : Forces 13 101 13 [1,3,0,9,0,6,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299095 : Forces 13 101 13 [1,3,12,9,0,6,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step299096 : Forces 13 101 13 [1,3,0,9,12,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299097 : Forces 13 101 13 [1,3,0,9,0,6,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207346 : Forces 13 101 12 [1,3,0,9,0,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299095⟩, True.intro⟩, step299096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207347 : Forces 13 101 12 [1,3,0,9,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131797 : Forces 13 101 11 [1,3,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207344⟩, True.intro⟩, step207345⟩, True.intro⟩, True.intro⟩, step207346⟩, True.intro⟩, step207347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207348 : Forces 13 101 12 [1,3,0,9,0,6,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299098 : Forces 13 101 13 [1,3,11,9,0,6,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step299099 : Forces 13 101 13 [1,3,11,9,12,6,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step299100 : Forces 13 101 13 [1,3,11,9,0,6,12,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step299101 : Forces 13 101 13 [1,3,11,9,0,6,0,10,8,12,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step207349 : Forces 13 101 12 [1,3,11,9,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299099⟩, True.intro⟩, step299100⟩, True.intro⟩, True.intro⟩, step299101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299102 : Forces 13 101 13 [1,3,0,9,11,6,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375056 : Forces 13 101 14 [1,3,12,9,11,6,0,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416976 : Forces 13 101 15 [1,3,12,9,11,6,13,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step416977 : Forces 13 101 15 [1,3,12,9,11,6,13,10,8,14,5,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step375057 : Forces 13 101 14 [1,3,12,9,11,6,13,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step416976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375058 : Forces 13 101 14 [1,3,12,9,11,6,0,10,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step299103 : Forces 13 101 13 [1,3,12,9,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375057⟩, True.intro⟩, True.intro⟩, step375058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299104 : Forces 13 101 13 [1,3,0,9,11,6,12,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step299105 : Forces 13 101 13 [1,3,0,9,11,6,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207350 : Forces 13 101 12 [1,3,0,9,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299104⟩, True.intro⟩, True.intro⟩, step299105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299106 : Forces 13 101 13 [1,3,0,9,0,6,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299107 : Forces 13 101 13 [1,3,12,9,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step299108 : Forces 13 101 13 [1,3,0,9,12,6,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step299109 : Forces 13 101 13 [1,3,0,9,0,6,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207351 : Forces 13 101 12 [1,3,0,9,0,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299107⟩, True.intro⟩, step299108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207352 : Forces 13 101 12 [1,3,0,9,0,6,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131798 : Forces 13 101 11 [1,3,0,9,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207349⟩, True.intro⟩, step207350⟩, True.intro⟩, step207351⟩, True.intro⟩, True.intro⟩, step207352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207353 : Forces 13 101 12 [1,3,0,9,0,6,0,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207354 : Forces 13 101 12 [1,3,11,9,0,6,0,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207355 : Forces 13 101 12 [1,3,0,9,11,6,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step207356 : Forces 13 101 12 [1,3,0,9,0,6,11,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step299110 : Forces 13 101 13 [1,3,0,9,0,6,0,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step299111 : Forces 13 101 13 [1,3,12,9,0,6,0,11,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299112 : Forces 13 101 13 [1,3,0,9,12,6,0,11,8,10,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step299113 : Forces 13 101 13 [1,3,0,9,0,6,12,11,8,10,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step207357 : Forces 13 101 12 [1,3,0,9,0,6,0,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step299110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299111⟩, True.intro⟩, step299112⟩, True.intro⟩, step299113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131799 : Forces 13 101 11 [1,3,0,9,0,6,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step207353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207354⟩, True.intro⟩, step207355⟩, True.intro⟩, step207356⟩, step207357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72574 : Forces 13 101 10 [1,3,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131795⟩, True.intro⟩, step131796⟩, True.intro⟩, step131797⟩, step131798⟩, True.intro⟩, step131799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131800 : Forces 13 101 11 [1,3,0,0,9,6,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step207358 : Forces 13 101 12 [1,3,10,0,9,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step299114 : Forces 13 101 13 [1,3,10,11,9,6,0,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step299115 : Forces 13 101 13 [1,3,10,11,9,6,12,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step299116 : Forces 13 101 13 [1,3,10,11,9,6,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299117 : Forces 13 101 13 [1,3,10,11,9,6,0,0,8,12,5,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step207359 : Forces 13 101 12 [1,3,10,11,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299115⟩, step299116⟩, True.intro⟩, step299117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207360 : Forces 13 101 12 [1,3,10,0,9,6,11,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step299118 : Forces 13 101 13 [1,3,10,0,9,6,0,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446238 : Forces 13 101 17 [1,3,10,12,9,6,0,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446239 : Forces 13 101 17 [1,3,10,12,9,6,16,11,8,0,5,2] [] Required := by
  refine collision 0 5 6 9 35 ?_
  decide +kernel

theorem step446240 : Forces 13 101 17 [1,3,10,12,9,6,0,11,8,16,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step437726 : Forces 13 101 16 [1,3,10,12,9,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446239⟩, True.intro⟩, True.intro⟩, step446240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416978 : Forces 13 101 15 [1,3,10,12,9,6,0,11,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437726
  decide +kernel

theorem step375059 : Forces 13 101 14 [1,3,10,12,9,6,0,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416978
  decide +kernel

theorem step299119 : Forces 13 101 13 [1,3,10,12,9,6,0,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375059
  decide +kernel

theorem step446241 : Forces 13 101 17 [1,3,10,0,9,6,12,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446242 : Forces 13 101 17 [1,3,10,16,9,6,12,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446243 : Forces 13 101 17 [1,3,10,0,9,6,12,11,8,16,5,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step437727 : Forces 13 101 16 [1,3,10,0,9,6,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416979 : Forces 13 101 15 [1,3,10,0,9,6,12,11,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437727
  decide +kernel

theorem step375060 : Forces 13 101 14 [1,3,10,0,9,6,12,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416979
  decide +kernel

theorem step299120 : Forces 13 101 13 [1,3,10,0,9,6,12,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375060
  decide +kernel

theorem step299121 : Forces 13 101 13 [1,3,10,0,9,6,0,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207361 : Forces 13 101 12 [1,3,10,0,9,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299119⟩, True.intro⟩, True.intro⟩, step299120⟩, True.intro⟩, True.intro⟩, step299121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207362 : Forces 13 101 12 [1,3,10,0,9,6,0,0,8,11,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x113c73982908),(3334,p 0x44739c2108)] ?_
  decide +kernel

theorem step131801 : Forces 13 101 11 [1,3,10,0,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207359⟩, True.intro⟩, True.intro⟩, step207360⟩, step207361⟩, True.intro⟩, step207362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207363 : Forces 13 101 12 [1,3,0,10,9,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step207364 : Forces 13 101 12 [1,3,11,10,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step299122 : Forces 13 101 13 [1,3,0,10,9,6,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299123 : Forces 13 101 13 [1,3,12,10,9,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step375061 : Forces 13 101 14 [1,3,0,10,9,6,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375062 : Forces 13 101 14 [1,3,13,10,9,6,11,12,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step375063 : Forces 13 101 14 [1,3,0,10,9,6,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299124 : Forces 13 101 13 [1,3,0,10,9,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step375061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299125 : Forces 13 101 13 [1,3,0,10,9,6,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207365 : Forces 13 101 12 [1,3,0,10,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299124⟩, True.intro⟩, step299125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207366 : Forces 13 101 12 [1,3,0,10,9,6,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207367 : Forces 13 101 12 [1,3,0,10,9,6,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step131802 : Forces 13 101 11 [1,3,0,10,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207365⟩, step207366⟩, True.intro⟩, step207367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207368 : Forces 13 101 12 [1,3,0,0,9,6,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207369 : Forces 13 101 12 [1,3,11,0,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step299126 : Forces 13 101 13 [1,3,0,11,9,6,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299127 : Forces 13 101 13 [1,3,12,11,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299128 : Forces 13 101 13 [1,3,0,11,9,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299129 : Forces 13 101 13 [1,3,0,11,9,6,10,0,8,12,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step207370 : Forces 13 101 12 [1,3,0,11,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299128⟩, True.intro⟩, step299129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299130 : Forces 13 101 13 [1,3,0,0,9,6,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299131 : Forces 13 101 13 [1,3,12,0,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299132 : Forces 13 101 13 [1,3,0,12,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299133 : Forces 13 101 13 [1,3,0,0,9,6,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207371 : Forces 13 101 12 [1,3,0,0,9,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299131⟩, step299132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207372 : Forces 13 101 12 [1,3,0,0,9,6,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131803 : Forces 13 101 11 [1,3,0,0,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207369⟩, step207370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207371⟩, True.intro⟩, step207372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207373 : Forces 13 101 12 [1,3,0,0,9,6,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step207374 : Forces 13 101 12 [1,3,11,0,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step299134 : Forces 13 101 13 [1,3,0,11,9,6,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step299135 : Forces 13 101 13 [1,3,12,11,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step299136 : Forces 13 101 13 [1,3,0,11,9,6,12,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step299137 : Forces 13 101 13 [1,3,0,11,9,6,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step207375 : Forces 13 101 12 [1,3,0,11,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299136⟩, True.intro⟩, True.intro⟩, step299137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299138 : Forces 13 101 13 [1,3,0,0,9,6,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299139 : Forces 13 101 13 [1,3,12,0,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step299140 : Forces 13 101 13 [1,3,0,12,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299141 : Forces 13 101 13 [1,3,0,0,9,6,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207376 : Forces 13 101 12 [1,3,0,0,9,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299139⟩, step299140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207377 : Forces 13 101 12 [1,3,0,0,9,6,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131804 : Forces 13 101 11 [1,3,0,0,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207374⟩, step207375⟩, True.intro⟩, True.intro⟩, step207376⟩, True.intro⟩, True.intro⟩, step207377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131805 : Forces 13 101 11 [1,3,0,0,9,6,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72575 : Forces 13 101 10 [1,3,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131801⟩, step131802⟩, True.intro⟩, True.intro⟩, step131803⟩, step131804⟩, True.intro⟩, step131805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131806 : Forces 13 101 11 [1,3,0,0,0,6,9,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step207378 : Forces 13 101 12 [1,3,10,0,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step299142 : Forces 13 101 13 [1,3,10,11,0,6,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step446244 : Forces 13 101 17 [1,3,10,11,12,6,9,0,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step446245 : Forces 13 101 17 [1,3,10,11,12,6,9,16,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step446246 : Forces 13 101 17 [1,3,10,11,12,6,9,0,8,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437728 : Forces 13 101 16 [1,3,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step446244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446245⟩, True.intro⟩, step446246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416980 : Forces 13 101 15 [1,3,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step437728
  decide +kernel

theorem step375064 : Forces 13 101 14 [1,3,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416980
  decide +kernel

theorem step299143 : Forces 13 101 13 [1,3,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375064
  decide +kernel

theorem step299144 : Forces 13 101 13 [1,3,10,11,0,6,9,12,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step299145 : Forces 13 101 13 [1,3,10,11,0,6,9,0,8,12,5,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step207379 : Forces 13 101 12 [1,3,10,11,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299143⟩, True.intro⟩, True.intro⟩, step299144⟩, True.intro⟩, step299145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207380 : Forces 13 101 12 [1,3,10,0,11,6,9,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step299146 : Forces 13 101 13 [1,3,10,0,0,6,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step299147 : Forces 13 101 13 [1,3,10,12,0,6,9,11,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step446247 : Forces 13 101 17 [1,3,10,0,12,6,9,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446248 : Forces 13 101 17 [1,3,10,16,12,6,9,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 28 ?_
  decide +kernel

theorem step449750 : Forces 13 101 18 [1,3,10,0,12,6,9,11,8,16,5,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449751 : Forces 13 101 18 [1,3,10,17,12,6,9,11,8,16,5,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step446249 : Forces 13 101 17 [1,3,10,0,12,6,9,11,8,16,5,2] [] Required := by
  refine splitGap ?_ step449750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437729 : Forces 13 101 16 [1,3,10,0,12,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416981 : Forces 13 101 15 [1,3,10,0,12,6,9,11,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step437729
  decide +kernel

theorem step375065 : Forces 13 101 14 [1,3,10,0,12,6,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416981
  decide +kernel

theorem step299148 : Forces 13 101 13 [1,3,10,0,12,6,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375065
  decide +kernel

theorem step299149 : Forces 13 101 13 [1,3,10,0,0,6,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207381 : Forces 13 101 12 [1,3,10,0,0,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299147⟩, step299148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207382 : Forces 13 101 12 [1,3,10,0,0,6,9,0,8,11,5,2] [] Required := by
  refine priced 10000 [(385,p 0x2a4a0e25061e68841842082102),(769,p 0x264a0e21061e68841842082102),(384,p 0x264a0e21061e48841842082102),(1539,p 0x21081a2108)] ?_
  decide +kernel

theorem step131807 : Forces 13 101 11 [1,3,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207379⟩, step207380⟩, True.intro⟩, True.intro⟩, step207381⟩, True.intro⟩, step207382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207383 : Forces 13 101 12 [1,3,0,10,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207384 : Forces 13 101 12 [1,3,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299150 : Forces 13 101 13 [1,3,0,10,11,6,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299151 : Forces 13 101 13 [1,3,12,10,11,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299152 : Forces 13 101 13 [1,3,0,10,11,6,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299153 : Forces 13 101 13 [1,3,0,10,11,6,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207385 : Forces 13 101 12 [1,3,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299152⟩, True.intro⟩, step299153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299154 : Forces 13 101 13 [1,3,0,10,0,6,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299155 : Forces 13 101 13 [1,3,12,10,0,6,9,11,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step299156 : Forces 13 101 13 [1,3,0,10,12,6,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299157 : Forces 13 101 13 [1,3,0,10,0,6,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207386 : Forces 13 101 12 [1,3,0,10,0,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299155⟩, True.intro⟩, step299156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299158 : Forces 13 101 13 [1,3,0,10,0,6,9,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299159 : Forces 13 101 13 [1,3,12,10,0,6,9,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299160 : Forces 13 101 13 [1,3,0,10,12,6,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step375066 : Forces 13 101 14 [1,3,0,10,0,6,9,12,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375067 : Forces 13 101 14 [1,3,13,10,0,6,9,12,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375068 : Forces 13 101 14 [1,3,0,10,13,6,9,12,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step299161 : Forces 13 101 13 [1,3,0,10,0,6,9,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step375066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375067⟩, True.intro⟩, step375068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207387 : Forces 13 101 12 [1,3,0,10,0,6,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step299158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299159⟩, True.intro⟩, step299160⟩, True.intro⟩, True.intro⟩, step299161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131808 : Forces 13 101 11 [1,3,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207384⟩, True.intro⟩, step207385⟩, True.intro⟩, True.intro⟩, step207386⟩, True.intro⟩, step207387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207388 : Forces 13 101 12 [1,3,0,0,10,6,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207389 : Forces 13 101 12 [1,3,11,0,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299162 : Forces 13 101 13 [1,3,0,11,10,6,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299163 : Forces 13 101 13 [1,3,12,11,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299164 : Forces 13 101 13 [1,3,0,11,10,6,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step299165 : Forces 13 101 13 [1,3,0,11,10,6,9,0,8,12,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step207390 : Forces 13 101 12 [1,3,0,11,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299164⟩, True.intro⟩, step299165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299166 : Forces 13 101 13 [1,3,0,0,10,6,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299167 : Forces 13 101 13 [1,3,12,0,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299168 : Forces 13 101 13 [1,3,0,12,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step299169 : Forces 13 101 13 [1,3,0,0,10,6,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207391 : Forces 13 101 12 [1,3,0,0,10,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299167⟩, step299168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207392 : Forces 13 101 12 [1,3,0,0,10,6,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131809 : Forces 13 101 11 [1,3,0,0,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207389⟩, step207390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207391⟩, True.intro⟩, step207392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207393 : Forces 13 101 12 [1,3,0,0,0,6,9,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207394 : Forces 13 101 12 [1,3,11,0,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299170 : Forces 13 101 13 [1,3,0,11,0,6,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299171 : Forces 13 101 13 [1,3,12,11,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step299172 : Forces 13 101 13 [1,3,0,11,12,6,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step299173 : Forces 13 101 13 [1,3,0,11,0,6,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207395 : Forces 13 101 12 [1,3,0,11,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299171⟩, True.intro⟩, step299172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299174 : Forces 13 101 13 [1,3,0,0,11,6,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299175 : Forces 13 101 13 [1,3,12,0,11,6,9,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step375069 : Forces 13 101 14 [1,3,0,12,11,6,9,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375070 : Forces 13 101 14 [1,3,13,12,11,6,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step375071 : Forces 13 101 14 [1,3,0,12,11,6,9,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step299176 : Forces 13 101 13 [1,3,0,12,11,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299177 : Forces 13 101 13 [1,3,0,0,11,6,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207396 : Forces 13 101 12 [1,3,0,0,11,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299175⟩, step299176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207397 : Forces 13 101 12 [1,3,0,0,0,6,9,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131810 : Forces 13 101 11 [1,3,0,0,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207394⟩, step207395⟩, step207396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131811 : Forces 13 101 11 [1,3,0,0,0,6,9,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72576 : Forces 13 101 10 [1,3,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131807⟩, step131808⟩, step131809⟩, True.intro⟩, True.intro⟩, step131810⟩, True.intro⟩, step131811⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
