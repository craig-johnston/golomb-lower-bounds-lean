import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step110748 : Forces 13 101 11 [1,5,9,0,0,2,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step177897 : Forces 13 101 12 [1,5,9,10,0,2,0,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step177898 : Forces 13 101 12 [1,5,9,10,11,2,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step265890 : Forces 13 101 13 [1,5,9,10,0,2,11,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step265891 : Forces 13 101 13 [1,5,9,10,12,2,11,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step265892 : Forces 13 101 13 [1,5,9,10,0,2,11,12,8,0,4,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step265893 : Forces 13 101 13 [1,5,9,10,0,2,11,0,8,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177899 : Forces 13 101 12 [1,5,9,10,0,2,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step265890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265891⟩, True.intro⟩, True.intro⟩, step265892⟩, True.intro⟩, step265893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177900 : Forces 13 101 12 [1,5,9,10,0,2,0,11,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177901 : Forces 13 101 12 [1,5,9,10,0,2,0,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110749 : Forces 13 101 11 [1,5,9,10,0,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step177897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177898⟩, True.intro⟩, step177899⟩, step177900⟩, True.intro⟩, step177901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177902 : Forces 13 101 12 [1,5,9,0,10,2,0,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step177903 : Forces 13 101 12 [1,5,9,11,10,2,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step177904 : Forces 13 101 12 [1,5,9,0,10,2,11,0,8,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x16a5084202108),(3334,p 0x14a5084202108),(3333,p 0x84202108)] ?_
  decide +kernel

theorem step355650 : Forces 13 101 14 [1,5,9,0,10,2,0,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355651 : Forces 13 101 14 [1,5,9,13,10,2,0,11,8,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355652 : Forces 13 101 14 [1,5,9,0,10,2,13,11,8,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step355653 : Forces 13 101 14 [1,5,9,0,10,2,0,11,8,13,4,3] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step265894 : Forces 13 101 13 [1,5,9,0,10,2,0,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step355650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355651⟩, True.intro⟩, True.intro⟩, step355652⟩, True.intro⟩, True.intro⟩, step355653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177905 : Forces 13 101 12 [1,5,9,0,10,2,0,11,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265894
  decide +kernel

theorem step177906 : Forces 13 101 12 [1,5,9,0,10,2,0,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110750 : Forces 13 101 11 [1,5,9,0,10,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step177902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177903⟩, True.intro⟩, True.intro⟩, step177904⟩, step177905⟩, True.intro⟩, step177906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177907 : Forces 13 101 12 [1,5,9,0,0,2,10,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step355654 : Forces 13 101 14 [1,5,9,11,0,2,10,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355655 : Forces 13 101 14 [1,5,9,11,13,2,10,0,8,0,4,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step355656 : Forces 13 101 14 [1,5,9,11,0,2,10,13,8,0,4,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step355657 : Forces 13 101 14 [1,5,9,11,0,2,10,0,8,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step265895 : Forces 13 101 13 [1,5,9,11,0,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355655⟩, True.intro⟩, True.intro⟩, step355656⟩, True.intro⟩, step355657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177908 : Forces 13 101 12 [1,5,9,11,0,2,10,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265895
  decide +kernel

theorem step177909 : Forces 13 101 12 [1,5,9,0,11,2,10,0,8,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x16a5084202108),(3334,p 0x14a5084202108),(3333,p 0x84202108)] ?_
  decide +kernel

theorem step355658 : Forces 13 101 14 [1,5,9,0,0,2,10,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step444959 : Forces 13 101 17 [1,5,9,13,0,2,10,11,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step444960 : Forces 13 101 17 [1,5,9,13,16,2,10,11,8,0,4,3] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step444961 : Forces 13 101 17 [1,5,9,13,0,2,10,11,8,16,4,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step433519 : Forces 13 101 16 [1,5,9,13,0,2,10,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step444959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407200 : Forces 13 101 15 [1,5,9,13,0,2,10,11,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433519
  decide +kernel

theorem step355659 : Forces 13 101 14 [1,5,9,13,0,2,10,11,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step407200
  decide +kernel

theorem step355660 : Forces 13 101 14 [1,5,9,0,13,2,10,11,8,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step355661 : Forces 13 101 14 [1,5,9,0,0,2,10,11,8,13,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step265896 : Forces 13 101 13 [1,5,9,0,0,2,10,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step355658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355659⟩, step355660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177910 : Forces 13 101 12 [1,5,9,0,0,2,10,11,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265896
  decide +kernel

theorem step177911 : Forces 13 101 12 [1,5,9,0,0,2,10,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110751 : Forces 13 101 11 [1,5,9,0,0,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step177907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177908⟩, step177909⟩, True.intro⟩, True.intro⟩, step177910⟩, True.intro⟩, step177911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177912 : Forces 13 101 12 [1,5,9,0,0,2,0,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265897 : Forces 13 101 13 [1,5,9,11,0,2,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265898 : Forces 13 101 13 [1,5,9,11,12,2,0,10,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step265899 : Forces 13 101 13 [1,5,9,11,0,2,12,10,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step265900 : Forces 13 101 13 [1,5,9,11,0,2,0,10,8,12,4,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step177913 : Forces 13 101 12 [1,5,9,11,0,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265898⟩, True.intro⟩, step265899⟩, True.intro⟩, True.intro⟩, step265900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265901 : Forces 13 101 13 [1,5,9,0,11,2,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step265902 : Forces 13 101 13 [1,5,9,12,11,2,0,10,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265903 : Forces 13 101 13 [1,5,9,0,11,2,12,10,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step265904 : Forces 13 101 13 [1,5,9,0,11,2,0,10,8,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x3c73982108),(1,p 0x2108)] ?_
  decide +kernel

theorem step177914 : Forces 13 101 12 [1,5,9,0,11,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265902⟩, True.intro⟩, True.intro⟩, step265903⟩, True.intro⟩, True.intro⟩, step265904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265905 : Forces 13 101 13 [1,5,9,0,0,2,11,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step265906 : Forces 13 101 13 [1,5,9,12,0,2,11,10,8,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step265907 : Forces 13 101 13 [1,5,9,0,12,2,11,10,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step265908 : Forces 13 101 13 [1,5,9,0,0,2,11,10,8,12,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1e68841842082102),(1428,p 0x1a2108)] ?_
  decide +kernel

theorem step177915 : Forces 13 101 12 [1,5,9,0,0,2,11,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265906⟩, step265907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177916 : Forces 13 101 12 [1,5,9,0,0,2,0,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step110752 : Forces 13 101 11 [1,5,9,0,0,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step177912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177913⟩, step177914⟩, True.intro⟩, step177915⟩, True.intro⟩, True.intro⟩, step177916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110753 : Forces 13 101 11 [1,5,9,0,0,2,0,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step58394 : Forces 13 101 10 [1,5,9,0,0,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step110748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110749⟩, step110750⟩, True.intro⟩, step110751⟩, step110752⟩, True.intro⟩, step110753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110754 : Forces 13 101 11 [1,5,0,9,0,2,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177917 : Forces 13 101 12 [1,5,10,9,0,2,0,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step177918 : Forces 13 101 12 [1,5,10,9,11,2,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step265909 : Forces 13 101 13 [1,5,10,9,0,2,11,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step265910 : Forces 13 101 13 [1,5,10,9,12,2,11,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step265911 : Forces 13 101 13 [1,5,10,9,0,2,11,12,8,0,4,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step265912 : Forces 13 101 13 [1,5,10,9,0,2,11,0,8,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177919 : Forces 13 101 12 [1,5,10,9,0,2,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step265909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265910⟩, True.intro⟩, True.intro⟩, step265911⟩, True.intro⟩, step265912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177920 : Forces 13 101 12 [1,5,10,9,0,2,0,11,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177921 : Forces 13 101 12 [1,5,10,9,0,2,0,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step110755 : Forces 13 101 11 [1,5,10,9,0,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step177917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177918⟩, True.intro⟩, step177919⟩, step177920⟩, True.intro⟩, step177921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177922 : Forces 13 101 12 [1,5,0,9,10,2,0,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step177923 : Forces 13 101 12 [1,5,11,9,10,2,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step407201 : Forces 13 101 15 [1,5,0,9,10,2,11,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407202 : Forces 13 101 15 [1,5,14,9,10,2,11,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step433520 : Forces 13 101 16 [1,5,0,9,10,2,11,14,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433521 : Forces 13 101 16 [1,5,15,9,10,2,11,14,8,0,4,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step433522 : Forces 13 101 16 [1,5,0,9,10,2,11,14,8,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step407203 : Forces 13 101 15 [1,5,0,9,10,2,11,14,8,0,4,3] [] Required := by
  refine splitGap ?_ step433520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407204 : Forces 13 101 15 [1,5,0,9,10,2,11,0,8,14,4,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step355662 : Forces 13 101 14 [1,5,0,9,10,2,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407203⟩, True.intro⟩, step407204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265913 : Forces 13 101 13 [1,5,0,9,10,2,11,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355662
  decide +kernel

theorem step177924 : Forces 13 101 12 [1,5,0,9,10,2,11,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265913
  decide +kernel

theorem step177925 : Forces 13 101 12 [1,5,0,9,10,2,0,11,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step177926 : Forces 13 101 12 [1,5,0,9,10,2,0,0,8,11,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step110756 : Forces 13 101 11 [1,5,0,9,10,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step177922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177924⟩, step177925⟩, True.intro⟩, step177926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177927 : Forces 13 101 12 [1,5,0,9,0,2,10,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355663 : Forces 13 101 14 [1,5,11,9,0,2,10,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355664 : Forces 13 101 14 [1,5,11,9,13,2,10,0,8,0,4,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step355665 : Forces 13 101 14 [1,5,11,9,0,2,10,13,8,0,4,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step355666 : Forces 13 101 14 [1,5,11,9,0,2,10,0,8,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step265914 : Forces 13 101 13 [1,5,11,9,0,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355664⟩, True.intro⟩, True.intro⟩, step355665⟩, True.intro⟩, step355666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177928 : Forces 13 101 12 [1,5,11,9,0,2,10,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265914
  decide +kernel

theorem step407205 : Forces 13 101 15 [1,5,0,9,11,2,10,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407206 : Forces 13 101 15 [1,5,14,9,11,2,10,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step407207 : Forces 13 101 15 [1,5,0,9,11,2,10,14,8,0,4,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step407208 : Forces 13 101 15 [1,5,0,9,11,2,10,0,8,14,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step355667 : Forces 13 101 14 [1,5,0,9,11,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407207⟩, True.intro⟩, step407208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265915 : Forces 13 101 13 [1,5,0,9,11,2,10,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355667
  decide +kernel

theorem step177929 : Forces 13 101 12 [1,5,0,9,11,2,10,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265915
  decide +kernel

theorem step355668 : Forces 13 101 14 [1,5,0,9,0,2,10,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355669 : Forces 13 101 14 [1,5,13,9,0,2,10,11,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step407209 : Forces 13 101 15 [1,5,0,9,13,2,10,11,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407210 : Forces 13 101 15 [1,5,14,9,13,2,10,11,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step407211 : Forces 13 101 15 [1,5,0,9,13,2,10,11,8,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step355670 : Forces 13 101 14 [1,5,0,9,13,2,10,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step407209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355671 : Forces 13 101 14 [1,5,0,9,0,2,10,11,8,13,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step265916 : Forces 13 101 13 [1,5,0,9,0,2,10,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step355668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355669⟩, True.intro⟩, step355670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177930 : Forces 13 101 12 [1,5,0,9,0,2,10,11,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265916
  decide +kernel

theorem step355672 : Forces 13 101 14 [1,5,0,9,0,2,10,0,8,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355673 : Forces 13 101 14 [1,5,13,9,0,2,10,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355674 : Forces 13 101 14 [1,5,0,9,13,2,10,0,8,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step355675 : Forces 13 101 14 [1,5,0,9,0,2,10,13,8,11,4,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step265917 : Forces 13 101 13 [1,5,0,9,0,2,10,0,8,11,4,3] [] Required := by
  refine splitGap ?_ step355672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355673⟩, True.intro⟩, step355674⟩, True.intro⟩, True.intro⟩, step355675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177931 : Forces 13 101 12 [1,5,0,9,0,2,10,0,8,11,4,3] [] Required := by
  refine advance 5 7 ?_ step265917
  decide +kernel

theorem step110757 : Forces 13 101 11 [1,5,0,9,0,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step177927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177928⟩, True.intro⟩, step177929⟩, True.intro⟩, True.intro⟩, step177930⟩, True.intro⟩, step177931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177932 : Forces 13 101 12 [1,5,0,9,0,2,0,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265918 : Forces 13 101 13 [1,5,11,9,0,2,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265919 : Forces 13 101 13 [1,5,11,9,12,2,0,10,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step355676 : Forces 13 101 14 [1,5,11,9,0,2,12,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step355677 : Forces 13 101 14 [1,5,11,9,13,2,12,10,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step355678 : Forces 13 101 14 [1,5,11,9,0,2,12,10,8,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step265920 : Forces 13 101 13 [1,5,11,9,0,2,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step355676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265921 : Forces 13 101 13 [1,5,11,9,0,2,0,10,8,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177933 : Forces 13 101 12 [1,5,11,9,0,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265919⟩, True.intro⟩, step265920⟩, True.intro⟩, True.intro⟩, step265921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265922 : Forces 13 101 13 [1,5,0,9,11,2,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265923 : Forces 13 101 13 [1,5,12,9,11,2,0,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step265924 : Forces 13 101 13 [1,5,0,9,11,2,12,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step265925 : Forces 13 101 13 [1,5,0,9,11,2,0,10,8,12,4,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step177934 : Forces 13 101 12 [1,5,0,9,11,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265924⟩, True.intro⟩, True.intro⟩, step265925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265926 : Forces 13 101 13 [1,5,0,9,0,2,11,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265927 : Forces 13 101 13 [1,5,12,9,0,2,11,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step265928 : Forces 13 101 13 [1,5,0,9,12,2,11,10,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step265929 : Forces 13 101 13 [1,5,0,9,0,2,11,10,8,12,4,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step177935 : Forces 13 101 12 [1,5,0,9,0,2,11,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265927⟩, True.intro⟩, step265928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177936 : Forces 13 101 12 [1,5,0,9,0,2,0,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step110758 : Forces 13 101 11 [1,5,0,9,0,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step177932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177933⟩, True.intro⟩, step177934⟩, True.intro⟩, step177935⟩, True.intro⟩, True.intro⟩, step177936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177937 : Forces 13 101 12 [1,5,0,9,0,2,0,0,8,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177938 : Forces 13 101 12 [1,5,11,9,0,2,0,0,8,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step177939 : Forces 13 101 12 [1,5,0,9,11,2,0,0,8,10,4,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step265930 : Forces 13 101 13 [1,5,0,9,0,2,11,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step265931 : Forces 13 101 13 [1,5,12,9,0,2,11,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265932 : Forces 13 101 13 [1,5,0,9,12,2,11,0,8,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265933 : Forces 13 101 13 [1,5,0,9,0,2,11,12,8,10,4,3] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step177940 : Forces 13 101 12 [1,5,0,9,0,2,11,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step265930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265931⟩, True.intro⟩, step265932⟩, True.intro⟩, True.intro⟩, step265933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265934 : Forces 13 101 13 [1,5,0,9,0,2,0,11,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265935 : Forces 13 101 13 [1,5,12,9,0,2,0,11,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265936 : Forces 13 101 13 [1,5,0,9,12,2,0,11,8,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265937 : Forces 13 101 13 [1,5,0,9,0,2,12,11,8,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177941 : Forces 13 101 12 [1,5,0,9,0,2,0,11,8,10,4,3] [] Required := by
  refine splitGap ?_ step265934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265935⟩, True.intro⟩, step265936⟩, True.intro⟩, step265937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110759 : Forces 13 101 11 [1,5,0,9,0,2,0,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step177937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177938⟩, True.intro⟩, step177939⟩, True.intro⟩, step177940⟩, step177941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58395 : Forces 13 101 10 [1,5,0,9,0,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step110754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110755⟩, True.intro⟩, step110756⟩, True.intro⟩, step110757⟩, step110758⟩, True.intro⟩, step110759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110760 : Forces 13 101 11 [1,5,0,0,9,2,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265938 : Forces 13 101 13 [1,5,10,0,9,2,0,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step265939 : Forces 13 101 13 [1,5,10,12,9,2,0,0,8,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step265940 : Forces 13 101 13 [1,5,10,0,9,2,12,0,8,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x16a5084202108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step355679 : Forces 13 101 14 [1,5,10,0,9,2,0,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355680 : Forces 13 101 14 [1,5,10,13,9,2,0,12,8,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355681 : Forces 13 101 14 [1,5,10,0,9,2,13,12,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step355682 : Forces 13 101 14 [1,5,10,0,9,2,0,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265941 : Forces 13 101 13 [1,5,10,0,9,2,0,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step355679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355680⟩, True.intro⟩, True.intro⟩, step355681⟩, True.intro⟩, True.intro⟩, step355682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265942 : Forces 13 101 13 [1,5,10,0,9,2,0,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177942 : Forces 13 101 12 [1,5,10,0,9,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step265938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265939⟩, True.intro⟩, True.intro⟩, step265940⟩, step265941⟩, True.intro⟩, step265942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110761 : Forces 13 101 11 [1,5,10,0,9,2,0,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177942
  decide +kernel

theorem step265943 : Forces 13 101 13 [1,5,0,10,9,2,0,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265944 : Forces 13 101 13 [1,5,12,10,9,2,0,0,8,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step355683 : Forces 13 101 14 [1,5,0,10,9,2,12,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355684 : Forces 13 101 14 [1,5,13,10,9,2,12,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355685 : Forces 13 101 14 [1,5,0,10,9,2,12,13,8,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step355686 : Forces 13 101 14 [1,5,0,10,9,2,12,0,8,13,4,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step265945 : Forces 13 101 13 [1,5,0,10,9,2,12,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355685⟩, True.intro⟩, step355686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355687 : Forces 13 101 14 [1,5,0,10,9,2,0,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355688 : Forces 13 101 14 [1,5,13,10,9,2,0,12,8,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step407212 : Forces 13 101 15 [1,5,0,10,9,2,13,12,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407213 : Forces 13 101 15 [1,5,14,10,9,2,13,12,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407214 : Forces 13 101 15 [1,5,0,10,9,2,13,12,8,14,4,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step355689 : Forces 13 101 14 [1,5,0,10,9,2,13,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step407212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355690 : Forces 13 101 14 [1,5,0,10,9,2,0,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265946 : Forces 13 101 13 [1,5,0,10,9,2,0,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step355687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355689⟩, True.intro⟩, True.intro⟩, step355690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265947 : Forces 13 101 13 [1,5,0,10,9,2,0,0,8,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177943 : Forces 13 101 12 [1,5,0,10,9,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step265943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265945⟩, step265946⟩, True.intro⟩, step265947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110762 : Forces 13 101 11 [1,5,0,10,9,2,0,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177943
  decide +kernel

theorem step355691 : Forces 13 101 14 [1,5,0,0,9,2,10,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step407215 : Forces 13 101 15 [1,5,13,0,9,2,10,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433523 : Forces 13 101 16 [1,5,13,14,9,2,10,0,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433524 : Forces 13 101 16 [1,5,13,14,9,2,10,15,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step433525 : Forces 13 101 16 [1,5,13,14,9,2,10,0,8,15,4,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step407216 : Forces 13 101 15 [1,5,13,14,9,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step433523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433524⟩, True.intro⟩, step433525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433526 : Forces 13 101 16 [1,5,13,0,9,2,10,14,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433527 : Forces 13 101 16 [1,5,13,15,9,2,10,14,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step433528 : Forces 13 101 16 [1,5,13,0,9,2,10,14,8,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step407217 : Forces 13 101 15 [1,5,13,0,9,2,10,14,8,0,4,3] [] Required := by
  refine splitGap ?_ step433526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407218 : Forces 13 101 15 [1,5,13,0,9,2,10,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355692 : Forces 13 101 14 [1,5,13,0,9,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407217⟩, True.intro⟩, step407218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407219 : Forces 13 101 15 [1,5,0,13,9,2,10,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433529 : Forces 13 101 16 [1,5,14,13,9,2,10,0,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433530 : Forces 13 101 16 [1,5,14,13,9,2,10,15,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step433531 : Forces 13 101 16 [1,5,14,13,9,2,10,0,8,15,4,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407220 : Forces 13 101 15 [1,5,14,13,9,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step433529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433530⟩, True.intro⟩, step433531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407221 : Forces 13 101 15 [1,5,0,13,9,2,10,14,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407222 : Forces 13 101 15 [1,5,0,13,9,2,10,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355693 : Forces 13 101 14 [1,5,0,13,9,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407221⟩, True.intro⟩, step407222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355694 : Forces 13 101 14 [1,5,0,0,9,2,10,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step355695 : Forces 13 101 14 [1,5,0,0,9,2,10,0,8,13,4,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step265948 : Forces 13 101 13 [1,5,0,0,9,2,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355692⟩, step355693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355694⟩, True.intro⟩, step355695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177944 : Forces 13 101 12 [1,5,0,0,9,2,10,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265948
  decide +kernel

theorem step110763 : Forces 13 101 11 [1,5,0,0,9,2,10,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177944
  decide +kernel

theorem step265949 : Forces 13 101 13 [1,5,0,0,9,2,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step265950 : Forces 13 101 13 [1,5,12,0,9,2,0,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355696 : Forces 13 101 14 [1,5,0,12,9,2,0,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355697 : Forces 13 101 14 [1,5,13,12,9,2,0,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355698 : Forces 13 101 14 [1,5,0,12,9,2,13,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step355699 : Forces 13 101 14 [1,5,0,12,9,2,0,10,8,13,4,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step265951 : Forces 13 101 13 [1,5,0,12,9,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step355696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355698⟩, True.intro⟩, True.intro⟩, step355699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355700 : Forces 13 101 14 [1,5,0,0,9,2,12,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355701 : Forces 13 101 14 [1,5,13,0,9,2,12,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355702 : Forces 13 101 14 [1,5,0,13,9,2,12,10,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step355703 : Forces 13 101 14 [1,5,0,0,9,2,12,10,8,13,4,3] [] Required := by
  refine priced 4 [(1,p 0xd24318818c2)] ?_
  decide +kernel

theorem step265952 : Forces 13 101 13 [1,5,0,0,9,2,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step355700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355701⟩, step355702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355704 : Forces 13 101 14 [1,5,0,0,9,2,0,10,8,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355705 : Forces 13 101 14 [1,5,13,0,9,2,0,10,8,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355706 : Forces 13 101 14 [1,5,0,13,9,2,0,10,8,12,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step355707 : Forces 13 101 14 [1,5,0,0,9,2,13,10,8,12,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step265953 : Forces 13 101 13 [1,5,0,0,9,2,0,10,8,12,4,3] [] Required := by
  refine splitGap ?_ step355704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355705⟩, step355706⟩, True.intro⟩, True.intro⟩, step355707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177945 : Forces 13 101 12 [1,5,0,0,9,2,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265950⟩, step265951⟩, True.intro⟩, True.intro⟩, step265952⟩, True.intro⟩, True.intro⟩, step265953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110764 : Forces 13 101 11 [1,5,0,0,9,2,0,10,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step177945
  decide +kernel

theorem step110765 : Forces 13 101 11 [1,5,0,0,9,2,0,0,8,10,4,3] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step58396 : Forces 13 101 10 [1,5,0,0,9,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step110760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110761⟩, step110762⟩, True.intro⟩, True.intro⟩, step110763⟩, step110764⟩, True.intro⟩, step110765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110766 : Forces 13 101 11 [1,5,0,0,0,2,9,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step265954 : Forces 13 101 13 [1,5,10,0,0,2,9,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step355708 : Forces 13 101 14 [1,5,10,12,0,2,9,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step355709 : Forces 13 101 14 [1,5,10,12,13,2,9,0,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step355710 : Forces 13 101 14 [1,5,10,12,0,2,9,13,8,0,4,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step355711 : Forces 13 101 14 [1,5,10,12,0,2,9,0,8,13,4,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step265955 : Forces 13 101 13 [1,5,10,12,0,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355709⟩, True.intro⟩, True.intro⟩, step355710⟩, True.intro⟩, step355711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265956 : Forces 13 101 13 [1,5,10,0,12,2,9,0,8,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step355712 : Forces 13 101 14 [1,5,10,0,0,2,9,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step355713 : Forces 13 101 14 [1,5,10,13,0,2,9,12,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step355714 : Forces 13 101 14 [1,5,10,0,13,2,9,12,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step355715 : Forces 13 101 14 [1,5,10,0,0,2,9,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265957 : Forces 13 101 13 [1,5,10,0,0,2,9,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step355712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355713⟩, step355714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265958 : Forces 13 101 13 [1,5,10,0,0,2,9,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177946 : Forces 13 101 12 [1,5,10,0,0,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step265954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265955⟩, step265956⟩, True.intro⟩, True.intro⟩, step265957⟩, True.intro⟩, step265958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110767 : Forces 13 101 11 [1,5,10,0,0,2,9,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177946
  decide +kernel

theorem step265959 : Forces 13 101 13 [1,5,0,10,0,2,9,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step355716 : Forces 13 101 14 [1,5,12,10,0,2,9,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step407223 : Forces 13 101 15 [1,5,12,10,13,2,9,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407224 : Forces 13 101 15 [1,5,12,10,13,2,9,14,8,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407225 : Forces 13 101 15 [1,5,12,10,13,2,9,0,8,14,4,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step355717 : Forces 13 101 14 [1,5,12,10,13,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407224⟩, True.intro⟩, step407225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355718 : Forces 13 101 14 [1,5,12,10,0,2,9,13,8,0,4,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step355719 : Forces 13 101 14 [1,5,12,10,0,2,9,0,8,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step265960 : Forces 13 101 13 [1,5,12,10,0,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355717⟩, True.intro⟩, True.intro⟩, step355718⟩, True.intro⟩, step355719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355720 : Forces 13 101 14 [1,5,0,10,12,2,9,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355721 : Forces 13 101 14 [1,5,13,10,12,2,9,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355722 : Forces 13 101 14 [1,5,0,10,12,2,9,13,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step433532 : Forces 13 101 16 [1,5,0,10,12,2,9,0,8,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step433533 : Forces 13 101 16 [1,5,15,10,12,2,9,0,8,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433534 : Forces 13 101 16 [1,5,0,10,12,2,9,15,8,13,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step407226 : Forces 13 101 15 [1,5,0,10,12,2,9,0,8,13,4,3] [] Required := by
  refine splitGap ?_ step433532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355723 : Forces 13 101 14 [1,5,0,10,12,2,9,0,8,13,4,3] [] Required := by
  refine advance 4 6 ?_ step407226
  decide +kernel

theorem step265961 : Forces 13 101 13 [1,5,0,10,12,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355722⟩, True.intro⟩, step355723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355724 : Forces 13 101 14 [1,5,0,10,0,2,9,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355725 : Forces 13 101 14 [1,5,13,10,0,2,9,12,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step355726 : Forces 13 101 14 [1,5,0,10,13,2,9,12,8,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step355727 : Forces 13 101 14 [1,5,0,10,0,2,9,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265962 : Forces 13 101 13 [1,5,0,10,0,2,9,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step355724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355725⟩, True.intro⟩, step355726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355728 : Forces 13 101 14 [1,5,0,10,0,2,9,0,8,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355729 : Forces 13 101 14 [1,5,13,10,0,2,9,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355730 : Forces 13 101 14 [1,5,0,10,13,2,9,0,8,12,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step355731 : Forces 13 101 14 [1,5,0,10,0,2,9,13,8,12,4,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step265963 : Forces 13 101 13 [1,5,0,10,0,2,9,0,8,12,4,3] [] Required := by
  refine splitGap ?_ step355728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355729⟩, True.intro⟩, step355730⟩, True.intro⟩, True.intro⟩, step355731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177947 : Forces 13 101 12 [1,5,0,10,0,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step265959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265960⟩, True.intro⟩, step265961⟩, True.intro⟩, True.intro⟩, step265962⟩, True.intro⟩, step265963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110768 : Forces 13 101 11 [1,5,0,10,0,2,9,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177947
  decide +kernel

theorem step355732 : Forces 13 101 14 [1,5,0,0,10,2,9,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step407227 : Forces 13 101 15 [1,5,13,0,10,2,9,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433535 : Forces 13 101 16 [1,5,13,14,10,2,9,0,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433536 : Forces 13 101 16 [1,5,13,14,10,2,9,15,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step433537 : Forces 13 101 16 [1,5,13,14,10,2,9,0,8,15,4,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step407228 : Forces 13 101 15 [1,5,13,14,10,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step433535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433536⟩, True.intro⟩, step433537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433538 : Forces 13 101 16 [1,5,13,0,10,2,9,14,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433539 : Forces 13 101 16 [1,5,13,15,10,2,9,14,8,0,4,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step433540 : Forces 13 101 16 [1,5,13,0,10,2,9,14,8,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step407229 : Forces 13 101 15 [1,5,13,0,10,2,9,14,8,0,4,3] [] Required := by
  refine splitGap ?_ step433538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407230 : Forces 13 101 15 [1,5,13,0,10,2,9,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355733 : Forces 13 101 14 [1,5,13,0,10,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407229⟩, True.intro⟩, step407230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407231 : Forces 13 101 15 [1,5,0,13,10,2,9,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433541 : Forces 13 101 16 [1,5,14,13,10,2,9,0,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433542 : Forces 13 101 16 [1,5,14,13,10,2,9,15,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step433543 : Forces 13 101 16 [1,5,14,13,10,2,9,0,8,15,4,3] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step407232 : Forces 13 101 15 [1,5,14,13,10,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step433541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433542⟩, True.intro⟩, step433543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407233 : Forces 13 101 15 [1,5,0,13,10,2,9,14,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step407234 : Forces 13 101 15 [1,5,0,13,10,2,9,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355734 : Forces 13 101 14 [1,5,0,13,10,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step407231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407233⟩, True.intro⟩, step407234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355735 : Forces 13 101 14 [1,5,0,0,10,2,9,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step355736 : Forces 13 101 14 [1,5,0,0,10,2,9,0,8,13,4,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step265964 : Forces 13 101 13 [1,5,0,0,10,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step355732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355733⟩, step355734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355735⟩, True.intro⟩, step355736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177948 : Forces 13 101 12 [1,5,0,0,10,2,9,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265964
  decide +kernel

theorem step110769 : Forces 13 101 11 [1,5,0,0,10,2,9,0,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177948
  decide +kernel

theorem step265965 : Forces 13 101 13 [1,5,0,0,0,2,9,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step265966 : Forces 13 101 13 [1,5,12,0,0,2,9,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355737 : Forces 13 101 14 [1,5,0,12,0,2,9,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355738 : Forces 13 101 14 [1,5,13,12,0,2,9,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355739 : Forces 13 101 14 [1,5,0,12,13,2,9,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step355740 : Forces 13 101 14 [1,5,0,12,0,2,9,10,8,13,4,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step265967 : Forces 13 101 13 [1,5,0,12,0,2,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step355737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355738⟩, True.intro⟩, step355739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355741 : Forces 13 101 14 [1,5,0,0,12,2,9,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355742 : Forces 13 101 14 [1,5,13,0,12,2,9,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step355743 : Forces 13 101 14 [1,5,0,13,12,2,9,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step355744 : Forces 13 101 14 [1,5,0,0,12,2,9,10,8,13,4,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step265968 : Forces 13 101 13 [1,5,0,0,12,2,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step355741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355742⟩, step355743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265969 : Forces 13 101 13 [1,5,0,0,0,2,9,10,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177949 : Forces 13 101 12 [1,5,0,0,0,2,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step265965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265966⟩, step265967⟩, step265968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110770 : Forces 13 101 11 [1,5,0,0,0,2,9,10,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step177949
  decide +kernel

theorem step110771 : Forces 13 101 11 [1,5,0,0,0,2,9,0,8,10,4,3] [] Required := by
  refine priced 10000 [(333,p 0x5c941c4a0c3cd24418820c2),(667,p 0x4c941c420c3cd24418820c2),(1000,p 0x4c841c420c3cd24318818c2)] ?_
  decide +kernel

theorem step58397 : Forces 13 101 10 [1,5,0,0,0,2,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step110766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110767⟩, step110768⟩, step110769⟩, True.intro⟩, True.intro⟩, step110770⟩, True.intro⟩, step110771⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
