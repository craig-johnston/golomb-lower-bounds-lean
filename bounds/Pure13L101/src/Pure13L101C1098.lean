import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7206 : Forces 13 101 7 [1,0,0,3,0,5,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step35105 : Forces 13 101 9 [1,6,0,3,0,5,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step35106 : Forces 13 101 9 [1,6,8,3,0,5,0,4,0,0,0,2] [] Required := by
  refine priced 10007 [(313,p 0x65964c4a0a94731120a40c51862883142),(208,p 0xcb2a94941324e61a2948),(1667,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step35107 : Forces 13 101 9 [1,6,0,3,8,5,0,4,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step74860 : Forces 13 101 10 [1,6,0,3,0,5,8,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74861 : Forces 13 101 10 [1,6,9,3,0,5,8,4,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74862 : Forces 13 101 10 [1,6,0,3,9,5,8,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step74863 : Forces 13 101 10 [1,6,0,3,0,5,8,4,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step74864 : Forces 13 101 10 [1,6,0,3,0,5,8,4,0,9,0,2] [] Required := by
  refine priced 9996 [(222,p 0x3262d464c4a05a4e29262241483c618830c2),(222,p 0x3262d464c4a0524e292622414834418820c2),(889,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step134720 : Forces 13 101 11 [1,6,0,3,0,5,8,4,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step134721 : Forces 13 101 11 [1,6,10,3,0,5,8,4,0,0,9,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step134722 : Forces 13 101 11 [1,6,0,3,10,5,8,4,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134723 : Forces 13 101 11 [1,6,0,3,0,5,8,4,10,0,9,2] [] Required := by
  refine priced 10004 [(199,p 0xc98a48c520628e2d462649483c618830c2),(50,p 0xc98a48c520628e29462649483c618830c2),(199,p 0xc98a48c520628e294626414834518828c2),(796,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step418281 : Forces 13 101 15 [1,6,0,3,0,5,8,4,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418282 : Forces 13 101 15 [1,6,14,3,0,5,8,4,0,10,9,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step418283 : Forces 13 101 15 [1,6,0,3,14,5,8,4,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step418284 : Forces 13 101 15 [1,6,0,3,0,5,8,4,14,10,9,2] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step377177 : Forces 13 101 14 [1,6,0,3,0,5,8,4,0,10,9,2] [] Required := by
  refine splitGap ?_ step418281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418282⟩, True.intro⟩, step418283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303624 : Forces 13 101 13 [1,6,0,3,0,5,8,4,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step377177
  decide +kernel

theorem step211054 : Forces 13 101 12 [1,6,0,3,0,5,8,4,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step303624
  decide +kernel

theorem step134724 : Forces 13 101 11 [1,6,0,3,0,5,8,4,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step211054
  decide +kernel

theorem step74865 : Forces 13 101 10 [1,6,0,3,0,5,8,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step134720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134721⟩, True.intro⟩, step134722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134723⟩, step134724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35108 : Forces 13 101 9 [1,6,0,3,0,5,8,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step74860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74861⟩, True.intro⟩, step74862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74863⟩, step74864⟩, step74865⟩, True.intro⟩
  decide +kernel

theorem step35109 : Forces 13 101 9 [1,6,0,3,0,5,0,4,8,0,0,2] [] Required := by
  refine priced 10001 [(769,p 0x659314918a41524e622394834518828c2),(193,p 0x659314914a41324e61a314824418820c2),(192,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step74866 : Forces 13 101 10 [1,6,0,3,0,5,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74867 : Forces 13 101 10 [1,6,9,3,0,5,0,4,0,8,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0a94731120a40e51862883142),(271,p 0x3262d464c4a099273111ca40a51852882942),(810,p 0x64c5a8a94941320e61a3148)] ?_
  decide +kernel

theorem step74868 : Forces 13 101 10 [1,6,0,3,9,5,0,4,0,8,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step74869 : Forces 13 101 10 [1,6,0,3,0,5,9,4,0,8,0,2] [] Required := by
  refine priced 10000 [(625,p 0x3262d464c4a0524e292622414834518828c2),(312,p 0x19316a2a525025271a314824418820c2),(313,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step74870 : Forces 13 101 10 [1,6,0,3,0,5,0,4,9,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134725 : Forces 13 101 11 [1,6,0,3,0,5,0,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134726 : Forces 13 101 11 [1,6,10,3,0,5,0,4,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step134727 : Forces 13 101 11 [1,6,0,3,10,5,0,4,0,8,9,2] [] Required := by
  refine priced 9999 [(727,p 0x64c4a0a92730839441c834618830c2),(182,p 0x64c4a0a92730839441c82c418820c2)] ?_
  decide +kernel

theorem step134728 : Forces 13 101 11 [1,6,0,3,0,5,10,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step134729 : Forces 13 101 11 [1,6,0,3,0,5,0,4,10,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74871 : Forces 13 101 10 [1,6,0,3,0,5,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step134725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134726⟩, True.intro⟩, step134727⟩, True.intro⟩, step134728⟩, True.intro⟩, step134729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35110 : Forces 13 101 9 [1,6,0,3,0,5,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step74866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74867⟩, True.intro⟩, step74868⟩, True.intro⟩, step74869⟩, True.intro⟩, step74870⟩, True.intro⟩, step74871⟩, True.intro⟩
  decide +kernel

theorem step74872 : Forces 13 101 10 [1,6,0,3,0,5,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74873 : Forces 13 101 10 [1,6,9,3,0,5,0,4,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74874 : Forces 13 101 10 [1,6,0,3,9,5,0,4,0,0,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0a92730839441c834618830c2),(312,p 0x1964c4a0a92730839441c834518828c2),(313,p 0x1964b4a0992730839441c834518828c2),(312,p 0x2a4a52)] ?_
  decide +kernel

theorem step211055 : Forces 13 101 12 [1,6,0,3,0,5,9,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211056 : Forces 13 101 12 [1,6,11,3,0,5,9,4,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step211057 : Forces 13 101 12 [1,6,0,3,11,5,9,4,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step211058 : Forces 13 101 12 [1,6,0,3,0,5,9,4,11,0,8,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a48c520628e31462649483c618830c2),(267,p 0x32629229481a314824418820c2),(533,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step303625 : Forces 13 101 13 [1,6,0,3,0,5,9,4,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303626 : Forces 13 101 13 [1,6,12,3,0,5,9,4,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step303627 : Forces 13 101 13 [1,6,0,3,12,5,9,4,0,11,8,2] [] Required := by
  refine priced 10001 [(811,p 0xc98940a49c4a4c34518828c2),(270,p 0x5494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step303628 : Forces 13 101 13 [1,6,0,3,0,5,9,4,12,11,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step211059 : Forces 13 101 12 [1,6,0,3,0,5,9,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step303625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303626⟩, True.intro⟩, step303627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134730 : Forces 13 101 11 [1,6,0,3,0,5,9,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step211055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211056⟩, True.intro⟩, step211057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211058⟩, step211059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74875 : Forces 13 101 10 [1,6,0,3,0,5,9,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134730
  decide +kernel

theorem step211060 : Forces 13 101 12 [1,6,0,3,0,5,0,4,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211061 : Forces 13 101 12 [1,6,11,3,0,5,0,4,9,0,8,2] [] Required := by
  refine priced 10002 [(380,p 0xc98a48c520a92731120a40c51862883142),(126,p 0x32629231482649cc3462902946),(1013,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step211062 : Forces 13 101 12 [1,6,0,3,11,5,0,4,9,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step211063 : Forces 13 101 12 [1,6,0,3,0,5,11,4,9,0,8,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a48c520628e31462649483c618830c2),(267,p 0x32629229481a314824418820c2),(533,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step211064 : Forces 13 101 12 [1,6,0,3,0,5,0,4,9,11,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134731 : Forces 13 101 11 [1,6,0,3,0,5,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step211060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211061⟩, True.intro⟩, step211062⟩, True.intro⟩, step211063⟩, True.intro⟩, True.intro⟩, step211064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74876 : Forces 13 101 10 [1,6,0,3,0,5,0,4,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134731
  decide +kernel

theorem step211065 : Forces 13 101 12 [1,6,0,3,0,5,0,4,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211066 : Forces 13 101 12 [1,6,11,3,0,5,0,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step211067 : Forces 13 101 12 [1,6,0,3,11,5,0,4,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303629 : Forces 13 101 13 [1,6,0,3,0,5,11,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303630 : Forces 13 101 13 [1,6,12,3,0,5,11,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step303631 : Forces 13 101 13 [1,6,0,3,12,5,11,4,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step303632 : Forces 13 101 13 [1,6,0,3,0,5,11,4,12,9,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step211068 : Forces 13 101 12 [1,6,0,3,0,5,11,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step303629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303630⟩, True.intro⟩, step303631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211069 : Forces 13 101 12 [1,6,0,3,0,5,0,4,11,9,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134732 : Forces 13 101 11 [1,6,0,3,0,5,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step211065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211066⟩, True.intro⟩, step211067⟩, True.intro⟩, step211068⟩, True.intro⟩, step211069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74877 : Forces 13 101 10 [1,6,0,3,0,5,0,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134732
  decide +kernel

theorem step35111 : Forces 13 101 9 [1,6,0,3,0,5,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step74872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74873⟩, True.intro⟩, step74874⟩, True.intro⟩, step74875⟩, True.intro⟩, step74876⟩, step74877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15658 : Forces 13 101 8 [1,6,0,3,0,5,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step35105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35106⟩, True.intro⟩, step35107⟩, True.intro⟩, step35108⟩, True.intro⟩, step35109⟩, step35110⟩, step35111⟩, True.intro⟩
  decide +kernel

theorem step7207 : Forces 13 101 7 [1,6,0,3,0,5,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15658
  decide +kernel

theorem step7208 : Forces 13 101 7 [1,0,6,3,0,5,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step7209 : Forces 13 101 7 [1,0,0,3,6,5,0,4,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step7210 : Forces 13 101 7 [1,0,0,3,0,5,6,4,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7211 : Forces 13 101 7 [1,0,0,3,0,5,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15659 : Forces 13 101 8 [1,0,0,3,0,5,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step74878 : Forces 13 101 10 [1,7,0,3,0,5,0,4,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74879 : Forces 13 101 10 [1,7,9,3,0,5,0,4,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0a94731120a40e51862883142),(271,p 0x3262d464c4a099273111ca40a51852882942),(810,p 0x64c5a8a94941320e61a3148)] ?_
  decide +kernel

theorem step74880 : Forces 13 101 10 [1,7,0,3,9,5,0,4,0,6,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step74881 : Forces 13 101 10 [1,7,0,3,0,5,9,4,0,6,0,2] [] Required := by
  refine priced 10000 [(625,p 0x3262d464c4a0524e292622414834518828c2),(312,p 0x19316a2a525025271a314824418820c2),(313,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step74882 : Forces 13 101 10 [1,7,0,3,0,5,0,4,9,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134733 : Forces 13 101 11 [1,7,0,3,0,5,0,4,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134734 : Forces 13 101 11 [1,7,10,3,0,5,0,4,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step134735 : Forces 13 101 11 [1,7,0,3,10,5,0,4,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step134736 : Forces 13 101 11 [1,7,0,3,0,5,10,4,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step134737 : Forces 13 101 11 [1,7,0,3,0,5,0,4,10,6,9,2] [] Required := by
  refine priced 9999 [(508,p 0x1320e61e39482c418820c2),(678,p 0x1320e61e394824418820c2),(339,p 0x111ce61e314824418820c2),(170,p 0x1e39cc34629020c6)] ?_
  decide +kernel

theorem step74883 : Forces 13 101 10 [1,7,0,3,0,5,0,4,0,6,9,2] [] Required := by
  refine splitGap ?_ step134733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134734⟩, True.intro⟩, step134735⟩, True.intro⟩, step134736⟩, True.intro⟩, step134737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35112 : Forces 13 101 9 [1,7,0,3,0,5,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step74878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74879⟩, True.intro⟩, step74880⟩, True.intro⟩, step74881⟩, True.intro⟩, step74882⟩, True.intro⟩, step74883⟩, True.intro⟩
  decide +kernel

theorem step15660 : Forces 13 101 8 [1,7,0,3,0,5,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step35112
  decide +kernel

theorem step15661 : Forces 13 101 8 [1,0,7,3,0,5,0,4,0,6,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step15662 : Forces 13 101 8 [1,0,0,3,7,5,0,4,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step15663 : Forces 13 101 8 [1,0,0,3,0,5,7,4,0,6,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15664 : Forces 13 101 8 [1,0,0,3,0,5,0,4,7,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step35113 : Forces 13 101 9 [1,0,0,3,0,5,0,4,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step35114 : Forces 13 101 9 [1,8,0,3,0,5,0,4,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35115 : Forces 13 101 9 [1,0,8,3,0,5,0,4,0,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0xc96941324e61e394818a3122082),(834,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step35116 : Forces 13 101 9 [1,0,0,3,8,5,0,4,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step35117 : Forces 13 101 9 [1,0,0,3,0,5,8,4,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step35118 : Forces 13 101 9 [1,0,0,3,0,5,0,4,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step15665 : Forces 13 101 8 [1,0,0,3,0,5,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step35113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35114⟩, step35115⟩, True.intro⟩, step35116⟩, True.intro⟩, step35117⟩, True.intro⟩, step35118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7212 : Forces 13 101 7 [1,0,0,3,0,5,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step15659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15660⟩, step15661⟩, True.intro⟩, step15662⟩, True.intro⟩, step15663⟩, True.intro⟩, step15664⟩, True.intro⟩, step15665⟩, True.intro⟩
  decide +kernel

theorem step15666 : Forces 13 101 8 [1,0,0,3,0,5,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step15667 : Forces 13 101 8 [1,7,0,3,0,5,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15668 : Forces 13 101 8 [1,0,7,3,0,5,0,4,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x32c98941928e622414820a31a3082),(2,p 0x32c96941324e61a314814a3122082),(2,p 0x32a92941120e61a314814a3122082),(1,p 0x194c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step15669 : Forces 13 101 8 [1,0,0,3,7,5,0,4,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c98941924e61272883906962882),(227,p 0x32c98941720e61072883906962882),(511,p 0x32c98941320e61072883906962882),(228,p 0x32c98941320e61072873905962882),(57,p 0x324a5220e70a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step15670 : Forces 13 101 8 [1,0,0,3,0,5,7,4,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c624c4c829089a3082),(652,p 0x195494a04a4e3462904922082),(870,p 0x294a0a1082)] ?_
  decide +kernel

theorem step15671 : Forces 13 101 8 [1,0,0,3,0,5,0,4,7,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x32629231482e51cc4c929079a3082),(179,p 0x32629231482a49cc4c829069a3082),(669,p 0x3262922d482649cc3462905922082),(45,p 0x1929492649cc3462904922082),(848,p 0xa1082)] ?_
  decide +kernel

theorem step74884 : Forces 13 101 10 [1,0,0,3,0,5,0,4,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step211070 : Forces 13 101 12 [1,9,0,3,0,5,0,4,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211071 : Forces 13 101 12 [1,9,11,3,0,5,0,4,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step211072 : Forces 13 101 12 [1,9,0,3,11,5,0,4,0,7,6,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step211073 : Forces 13 101 12 [1,9,0,3,0,5,11,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step211074 : Forces 13 101 12 [1,9,0,3,0,5,0,4,11,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step134738 : Forces 13 101 11 [1,9,0,3,0,5,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step211070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211071⟩, True.intro⟩, step211072⟩, True.intro⟩, step211073⟩, True.intro⟩, step211074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74885 : Forces 13 101 10 [1,9,0,3,0,5,0,4,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step134738
  decide +kernel

theorem step74886 : Forces 13 101 10 [1,0,9,3,0,5,0,4,0,7,6,2] [] Required := by
  refine priced 10002 [(476,p 0xc98941324e622394818a3122082),(238,p 0xc98941324e61e394818a3122082),(953,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step74887 : Forces 13 101 10 [1,0,0,3,9,5,0,4,0,7,6,2] [] Required := by
  refine priced 10001 [(141,p 0xc98941524e610728839079a3082),(422,p 0xc98941524e61072883906962882),(141,p 0xc98941324e61072883906962882),(141,p 0xc98941324e61072873905962882),(141,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step74888 : Forces 13 101 10 [1,0,0,3,0,5,9,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step74889 : Forces 13 101 10 [1,0,0,3,0,5,0,4,9,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step35119 : Forces 13 101 9 [1,0,0,3,0,5,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step74884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74885⟩, step74886⟩, True.intro⟩, step74887⟩, True.intro⟩, step74888⟩, True.intro⟩, step74889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15672 : Forces 13 101 8 [1,0,0,3,0,5,0,4,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step35119
  decide +kernel

theorem step7213 : Forces 13 101 7 [1,0,0,3,0,5,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step15666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15667⟩, step15668⟩, True.intro⟩, step15669⟩, True.intro⟩, step15670⟩, True.intro⟩, step15671⟩, step15672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2883 : Forces 13 101 6 [1,0,0,3,0,5,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7207⟩, step7208⟩, True.intro⟩, step7209⟩, True.intro⟩, step7210⟩, True.intro⟩, step7211⟩, step7212⟩, step7213⟩, True.intro⟩
  decide +kernel

theorem step7214 : Forces 13 101 7 [1,0,0,3,0,0,5,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931281293934472905962882),(1,p 0x1965925281293913c62904922082),(1,p 0xcb2992940f34529038e1882)] ?_
  decide +kernel

theorem step35120 : Forces 13 101 9 [1,6,0,3,0,0,5,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step35121 : Forces 13 101 9 [1,6,8,3,0,0,5,4,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step35122 : Forces 13 101 9 [1,6,0,3,8,0,5,4,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step35123 : Forces 13 101 9 [1,6,0,3,0,8,5,4,0,0,0,2] [] Required := by
  refine priced 10007 [(364,p 0x65964c4a0624e312626494844718838c2),(91,p 0x65964c4a0624e292622414834518828c2),(545,p 0x32caa4a5025271a294824418820c2),(1182,p 0x325294)] ?_
  decide +kernel

theorem step35124 : Forces 13 101 9 [1,6,0,3,0,0,5,4,8,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step35125 : Forces 13 101 9 [1,6,0,3,0,0,5,4,0,8,0,2] [] Required := by
  refine priced 10004 [(488,p 0x64c5a8c98940a49c9a2414834518828c2),(244,p 0x64c5a8c98940a49c9a241482c518828c2),(488,p 0x64c5a8a92940949c89a294824418820c2),(243,p 0xc5ac318c),(1708,p 0x5ad6)] ?_
  decide +kernel

theorem step211075 : Forces 13 101 12 [1,6,0,3,0,0,5,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211076 : Forces 13 101 12 [1,6,11,3,0,0,5,4,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x65325281293912c52902946)] ?_
  decide +kernel

theorem step211077 : Forces 13 101 12 [1,6,0,3,11,0,5,4,0,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c4a0524e4c8314418834518828c2),(527,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step303633 : Forces 13 101 13 [1,6,0,3,0,11,5,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303634 : Forces 13 101 13 [1,6,12,3,0,11,5,4,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step303635 : Forces 13 101 13 [1,6,0,3,12,11,5,4,0,0,8,2] [] Required := by
  refine priced 10001 [(811,p 0x32c98940a49c4a4c34518828c2),(270,p 0x195494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step303636 : Forces 13 101 13 [1,6,0,3,0,11,5,4,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step303637 : Forces 13 101 13 [1,6,0,3,0,11,5,4,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step211078 : Forces 13 101 12 [1,6,0,3,0,11,5,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step303633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303634⟩, True.intro⟩, step303635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303636⟩, step303637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211079 : Forces 13 101 12 [1,6,0,3,0,0,5,4,11,0,8,2] [] Required := by
  refine priced 100 [(4,p 0x19314918a40c51caa2414834518828c2),(4,p 0x19314918a40a51c9a241482c518828c2),(1,p 0xc94a48a520896294824418820c2),(3,p 0xa528896294824418820c2)] ?_
  decide +kernel

theorem step303638 : Forces 13 101 13 [1,6,0,3,0,0,5,4,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303639 : Forces 13 101 13 [1,6,12,3,0,0,5,4,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step303640 : Forces 13 101 13 [1,6,0,3,12,0,5,4,0,11,8,2] [] Required := by
  refine priced 10001 [(811,p 0x64c4a0524e4c8314418834518828c2),(270,p 0x2a4a50252722318a2c418820c2)] ?_
  decide +kernel

theorem step303641 : Forces 13 101 13 [1,6,0,3,0,12,5,4,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step303642 : Forces 13 101 13 [1,6,0,3,0,0,5,4,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step211080 : Forces 13 101 12 [1,6,0,3,0,0,5,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step303638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303639⟩, True.intro⟩, step303640⟩, step303641⟩, True.intro⟩, True.intro⟩, step303642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134739 : Forces 13 101 11 [1,6,0,3,0,0,5,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step211075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211076⟩, True.intro⟩, step211077⟩, step211078⟩, True.intro⟩, True.intro⟩, step211079⟩, step211080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74890 : Forces 13 101 10 [1,6,0,3,0,0,5,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134739
  decide +kernel

theorem step35126 : Forces 13 101 9 [1,6,0,3,0,0,5,4,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step74890
  decide +kernel

theorem step15673 : Forces 13 101 8 [1,6,0,3,0,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step35120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35121⟩, True.intro⟩, step35122⟩, step35123⟩, True.intro⟩, True.intro⟩, step35124⟩, step35125⟩, step35126⟩, True.intro⟩
  decide +kernel

theorem step7215 : Forces 13 101 7 [1,6,0,3,0,0,5,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15673
  decide +kernel

theorem step7216 : Forces 13 101 7 [1,0,6,3,0,0,5,4,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 9 ?_
  decide +kernel

theorem step7217 : Forces 13 101 7 [1,0,0,3,6,0,5,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 9 ?_
  decide +kernel

theorem step7218 : Forces 13 101 7 [1,0,0,3,0,6,5,4,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7219 : Forces 13 101 7 [1,0,0,3,0,0,5,4,6,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step15674 : Forces 13 101 8 [1,0,0,3,0,0,5,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step15675 : Forces 13 101 8 [1,7,0,3,0,0,5,4,0,6,0,2] [] Required := by
  refine priced 10004 [(233,p 0x64c5a8c98940c49caa241483c518828c2),(232,p 0x64c5a8c98940b49c9a2414834518828c2),(233,p 0x64c5a8c98940a49c9a2414834518828c2),(465,p 0x3262d45494a089a294824418820c2),(1860,p 0x5ad6)] ?_
  decide +kernel

theorem step15676 : Forces 13 101 8 [1,0,7,3,0,0,5,4,0,6,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step15677 : Forces 13 101 8 [1,0,0,3,7,0,5,4,0,6,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15678 : Forces 13 101 8 [1,0,0,3,0,7,5,4,0,6,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15679 : Forces 13 101 8 [1,0,0,3,0,0,5,4,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step15680 : Forces 13 101 8 [1,0,0,3,0,0,5,4,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7220 : Forces 13 101 7 [1,0,0,3,0,0,5,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step15674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15675⟩, step15676⟩, True.intro⟩, step15677⟩, step15678⟩, True.intro⟩, True.intro⟩, step15679⟩, True.intro⟩, step15680⟩, True.intro⟩
  decide +kernel

theorem step15681 : Forces 13 101 8 [1,0,0,3,0,0,5,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step15682 : Forces 13 101 8 [1,7,0,3,0,0,5,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15683 : Forces 13 101 8 [1,0,7,3,0,0,5,4,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49caa2414820a31a3082),(909,p 0x32a92940949c896294814a3122082)] ?_
  decide +kernel

theorem step15684 : Forces 13 101 8 [1,0,0,3,7,0,5,4,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c98940c49c99262883106962882),(227,p 0x32c98940b49c89062883106962882),(511,p 0x32c98940949c89062883106962882),(228,p 0x32c98940949c89062873105962882),(57,p 0xc92948d18c50a1082),(170,p 0xa1082)] ?_
  decide +kernel

theorem step15685 : Forces 13 101 8 [1,0,0,3,0,7,5,4,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c624c4c829089a3082),(652,p 0x195494a04a4e3462904922082),(870,p 0x294a0a1082)] ?_
  decide +kernel

theorem step15686 : Forces 13 101 8 [1,0,0,3,0,0,5,4,7,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x326292314814a3934472906962882),(555,p 0x19314916a4133c62905922082),(556,p 0x34529438a1082)] ?_
  decide +kernel

theorem step15687 : Forces 13 101 8 [1,0,0,3,0,0,5,4,0,7,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x34529448a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step7221 : Forces 13 101 7 [1,0,0,3,0,0,5,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step15681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15682⟩, step15683⟩, True.intro⟩, step15684⟩, step15685⟩, True.intro⟩, True.intro⟩, step15686⟩, step15687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2884 : Forces 13 101 6 [1,0,0,3,0,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7215⟩, step7216⟩, True.intro⟩, step7217⟩, step7218⟩, True.intro⟩, True.intro⟩, step7219⟩, step7220⟩, step7221⟩, True.intro⟩
  decide +kernel

theorem step2885 : Forces 13 101 6 [1,0,0,3,0,0,0,4,5,0,0,2] [] Required := by
  refine priced 5001 [(22,p 0x1964c52462906554c82906962882),(403,p 0x1964c52462905534472906962882),(15,p 0x1964c52462904d33462904922082),(110,p 0x1964a52452904d12c52904922082),(264,p 0x62d618c60a1082)] ?_
  decide +kernel

end Pure13L101
