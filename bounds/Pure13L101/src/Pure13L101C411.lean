import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2190 : Forces 13 101 6 [1,0,0,0,0,3,0,2,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step12702 : Forces 13 101 8 [1,5,0,0,0,3,0,2,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step12703 : Forces 13 101 8 [1,5,7,0,0,3,0,2,0,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941528e62278c41862083102),(666,p 0x32caa4a504483986922106)] ?_
  decide +kernel

theorem step12704 : Forces 13 101 8 [1,5,0,7,0,3,0,2,0,0,0,4] [] Required := by
  refine priced 10002 [(463,p 0xcb2c98941728e622414834618830c2),(463,p 0xcb2b94941320e61e314824418820c2),(93,p 0xcb2b94941120e61e314824418820c2),(92,p 0xcb2b94941120e61a314824418820c2),(93,p 0xcb2a92941120e61a314824418820c2),(185,p 0x2e5294)] ?_
  decide +kernel

theorem step12705 : Forces 13 101 8 [1,5,0,0,7,3,0,2,0,0,0,4] [] Required := by
  refine priced 9997 [(714,p 0xcb2c98941728e612729134618830c2),(1429,p 0x5ca52818c6)] ?_
  decide +kernel

theorem step12706 : Forces 13 101 8 [1,5,0,0,0,3,7,2,0,0,0,4] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step12707 : Forces 13 101 8 [1,5,0,0,0,3,0,2,7,0,0,4] [] Required := by
  refine priced 8 [(1,p 0xcb262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step27779 : Forces 13 101 9 [1,5,0,0,0,3,0,2,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27780 : Forces 13 101 9 [1,5,8,0,0,3,0,2,0,7,0,4] [] Required := by
  refine priced 9997 [(256,p 0x64c5a8c98941524e62268c41862083102),(513,p 0x64c5a8a94941120e61e68841842082102),(1282,p 0x19316a2a52504483986962106),(513,p 0xb5ac294a)] ?_
  decide +kernel

theorem step27781 : Forces 13 101 9 [1,5,0,8,0,3,0,2,0,7,0,4] [] Required := by
  refine priced 10002 [(606,p 0x64c5a8c98941728e622414834618830c2),(152,p 0x64c5a8b94941320e61a314824418820c2),(303,p 0x64c5a8a94941120e61a294824418820c2),(151,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27782 : Forces 13 101 9 [1,5,0,0,8,3,0,2,0,7,0,4] [] Required := by
  refine priced 10001 [(130,p 0x64c5a8c98941728e612729134618830c2),(65,p 0x64c5a8c98941524e610729134618830c2),(130,p 0x64c5a8c98941524e610728f34618830c2),(454,p 0x64c5a8c98941524e610728d34518828c2),(520,p 0x3262d44c94a0890730b1c318818c2)] ?_
  decide +kernel

theorem step27783 : Forces 13 101 9 [1,5,0,0,0,3,8,2,0,7,0,4] [] Required := by
  refine priced 10002 [(435,p 0x64c5a8c98940b49c524c45134618830c2),(217,p 0x64c5a8b94940a49c4a4c44d24418820c2),(290,p 0x3262d454a4a04a4e34b24418820c2),(580,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step27784 : Forces 13 101 9 [1,5,0,0,0,3,0,2,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59713 : Forces 13 101 10 [1,5,0,0,0,3,0,2,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59714 : Forces 13 101 10 [1,5,9,0,0,3,0,2,0,7,8,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step59715 : Forces 13 101 10 [1,5,0,9,0,3,0,2,0,7,8,4] [] Required := by
  refine priced 16 [(1,p 0xc98941528e622414834518828c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step59716 : Forces 13 101 10 [1,5,0,0,9,3,0,2,0,7,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step59717 : Forces 13 101 10 [1,5,0,0,0,3,9,2,0,7,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step59718 : Forces 13 101 10 [1,5,0,0,0,3,0,2,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27785 : Forces 13 101 9 [1,5,0,0,0,3,0,2,0,7,8,4] [] Required := by
  refine splitGap ?_ step59713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59714⟩, step59715⟩, step59716⟩, True.intro⟩, step59717⟩, True.intro⟩, step59718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12708 : Forces 13 101 8 [1,5,0,0,0,3,0,2,0,7,0,4] [] Required := by
  refine splitGap ?_ step27779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27780⟩, step27781⟩, step27782⟩, True.intro⟩, step27783⟩, True.intro⟩, step27784⟩, True.intro⟩, step27785⟩, True.intro⟩
  decide +kernel

theorem step27786 : Forces 13 101 9 [1,5,0,0,0,3,0,2,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59719 : Forces 13 101 10 [1,5,8,0,0,3,0,2,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step59720 : Forces 13 101 10 [1,5,8,9,0,3,0,2,0,0,7,4] [] Required := by
  refine priced 9999 [(43,p 0x1964c4a0c98731324a41051882884142),(345,p 0x1964c4a0992731118a40c51862883142),(431,p 0x32a94941324e61a3148),(474,p 0x32a94941120e61a3148),(431,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step59721 : Forces 13 101 10 [1,5,8,0,9,3,0,2,0,0,7,4] [] Required := by
  refine priced 13 [(1,p 0x1964c4a0a92730839468c41862083102),(1,p 0xca64a504483982108)] ?_
  decide +kernel

theorem step59722 : Forces 13 101 10 [1,5,8,0,0,3,9,2,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59723 : Forces 13 101 10 [1,5,8,0,0,3,0,2,9,0,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112162 : Forces 13 101 11 [1,5,8,0,0,3,0,2,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step112163 : Forces 13 101 11 [1,5,8,10,0,3,0,2,0,9,7,4] [] Required := by
  refine priced 10001 [(741,p 0x172d282241cc3462902946),(370,p 0xb94941120e61a2948),(1482,p 0x99294111ce61a2948),(370,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step112164 : Forces 13 101 11 [1,5,8,0,10,3,0,2,0,9,7,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step112165 : Forces 13 101 11 [1,5,8,0,0,3,10,2,0,9,7,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step112166 : Forces 13 101 11 [1,5,8,0,0,3,0,2,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step59724 : Forces 13 101 10 [1,5,8,0,0,3,0,2,0,9,7,4] [] Required := by
  refine splitGap ?_ step112162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112163⟩, step112164⟩, True.intro⟩, step112165⟩, True.intro⟩, step112166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27787 : Forces 13 101 9 [1,5,8,0,0,3,0,2,0,0,7,4] [] Required := by
  refine splitGap ?_ step59719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59720⟩, step59721⟩, True.intro⟩, step59722⟩, True.intro⟩, step59723⟩, step59724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27788 : Forces 13 101 9 [1,5,0,8,0,3,0,2,0,0,7,4] [] Required := by
  refine priced 42 [(2,p 0x32c98941728e622414834618830c2),(1,p 0x32b96941324e622314824418820c2),(2,p 0x32a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step27789 : Forces 13 101 9 [1,5,0,0,8,3,0,2,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step27790 : Forces 13 101 9 [1,5,0,0,0,3,8,2,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step27791 : Forces 13 101 9 [1,5,0,0,0,3,0,2,8,0,7,4] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cd34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x325a922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step59725 : Forces 13 101 10 [1,5,0,0,0,3,0,2,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59726 : Forces 13 101 10 [1,5,9,0,0,3,0,2,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step112167 : Forces 13 101 11 [1,5,0,9,0,3,0,2,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112168 : Forces 13 101 11 [1,5,10,9,0,3,0,2,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step112169 : Forces 13 101 11 [1,5,0,9,10,3,0,2,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step112170 : Forces 13 101 11 [1,5,0,9,0,3,10,2,0,8,7,4] [] Required := by
  refine collision 5 8 9 11 15 ?_
  decide +kernel

theorem step112171 : Forces 13 101 11 [1,5,0,9,0,3,0,2,10,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59727 : Forces 13 101 10 [1,5,0,9,0,3,0,2,0,8,7,4] [] Required := by
  refine splitGap ?_ step112167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112168⟩, True.intro⟩, step112169⟩, True.intro⟩, step112170⟩, True.intro⟩, step112171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112172 : Forces 13 101 11 [1,5,0,0,9,3,0,2,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112173 : Forces 13 101 11 [1,5,10,0,9,3,0,2,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step112174 : Forces 13 101 11 [1,5,0,10,9,3,0,2,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step112175 : Forces 13 101 11 [1,5,0,0,9,3,10,2,0,8,7,4] [] Required := by
  refine collision 5 8 9 11 15 ?_
  decide +kernel

theorem step112176 : Forces 13 101 11 [1,5,0,0,9,3,0,2,10,8,7,4] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step59728 : Forces 13 101 10 [1,5,0,0,9,3,0,2,0,8,7,4] [] Required := by
  refine splitGap ?_ step112172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112173⟩, step112174⟩, True.intro⟩, True.intro⟩, step112175⟩, True.intro⟩, step112176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59729 : Forces 13 101 10 [1,5,0,0,0,3,9,2,0,8,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59730 : Forces 13 101 10 [1,5,0,0,0,3,0,2,9,8,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27792 : Forces 13 101 9 [1,5,0,0,0,3,0,2,0,8,7,4] [] Required := by
  refine splitGap ?_ step59725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59726⟩, step59727⟩, step59728⟩, True.intro⟩, step59729⟩, True.intro⟩, step59730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12709 : Forces 13 101 8 [1,5,0,0,0,3,0,2,0,0,7,4] [] Required := by
  refine splitGap ?_ step27786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27787⟩, step27788⟩, step27789⟩, True.intro⟩, step27790⟩, True.intro⟩, step27791⟩, step27792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5774 : Forces 13 101 7 [1,5,0,0,0,3,0,2,0,0,0,4] [] Required := by
  refine splitGap ?_ step12702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12703⟩, step12704⟩, step12705⟩, True.intro⟩, step12706⟩, True.intro⟩, step12707⟩, step12708⟩, step12709⟩, True.intro⟩
  decide +kernel

theorem step2191 : Forces 13 101 6 [1,5,0,0,0,3,0,2,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step5774
  decide +kernel

theorem step2192 : Forces 13 101 6 [1,0,5,0,0,3,0,2,0,0,0,4] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step2193 : Forces 13 101 6 [1,0,0,5,0,3,0,2,0,0,0,4] [] Required := by
  refine priced 10000 [(287,p 0x1965931282a51cc44829069a3082),(17,p 0x1965931282a49cc44829069a3082),(287,p 0x1965931282a49cc4482906922082),(169,p 0x1965931282649cc3c62904922082),(507,p 0x1965525282241cc3462904922082),(253,p 0x17294a0a1082),(338,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2194 : Forces 13 101 6 [1,0,0,0,5,3,0,2,0,0,0,4] [] Required := by
  refine priced 9998 [(588,p 0x1965931282a49cc24e51e69a3082),(294,p 0x1965729282241cc20e51a58e1882),(294,p 0x1965729282241cc20e51a38e1882),(589,p 0x64a52838a1082),(196,p 0x316b0a1082),(196,p 0xc5ac1084)] ?_
  decide +kernel

theorem step2195 : Forces 13 101 6 [1,0,0,0,0,3,5,2,0,0,0,4] [] Required := by
  refine priced 9998 [(236,p 0x19659312818938c498aa68a24082),(433,p 0x19655292814938a4988964922082),(79,p 0x6594c94a069648e1882),(433,p 0x6594c94a069638e1882),(433,p 0x6594c94a069238e1882),(79,p 0x1955325281238e1882)] ?_
  decide +kernel

theorem step2196 : Forces 13 101 6 [1,0,0,0,0,3,0,2,5,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step2197 : Forces 13 101 6 [1,0,0,0,0,3,0,2,0,5,0,4] [] Required := by
  refine priced 4 [(1,p 0x19316a2a525044839869a48e1882)] ?_
  decide +kernel

theorem step5775 : Forces 13 101 7 [1,0,0,0,0,3,0,2,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step27793 : Forces 13 101 9 [1,6,0,0,0,3,0,2,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112177 : Forces 13 101 11 [1,6,8,0,0,3,0,2,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step112178 : Forces 13 101 11 [1,6,8,10,0,3,0,2,0,0,5,4] [] Required := by
  refine priced 10002 [(164,p 0x1964c4a099273111ca40c51862883142),(656,p 0x65931282649cc4462903146),(164,p 0x32a92941120e61a3148),(655,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step179745 : Forces 13 101 12 [1,6,8,0,10,3,0,2,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step179746 : Forces 13 101 12 [1,6,8,11,10,3,0,2,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step179747 : Forces 13 101 12 [1,6,8,0,10,3,11,2,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step179748 : Forces 13 101 12 [1,6,8,0,10,3,0,2,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step267660 : Forces 13 101 13 [1,6,8,0,10,3,0,2,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step267661 : Forces 13 101 13 [1,6,8,12,10,3,0,2,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267662 : Forces 13 101 13 [1,6,8,0,10,3,12,2,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267663 : Forces 13 101 13 [1,6,8,0,10,3,0,2,12,11,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step179749 : Forces 13 101 12 [1,6,8,0,10,3,0,2,0,11,5,4] [] Required := by
  refine splitGap ?_ step267660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267661⟩, True.intro⟩, True.intro⟩, step267662⟩, True.intro⟩, step267663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112179 : Forces 13 101 11 [1,6,8,0,10,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step179745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179746⟩, True.intro⟩, True.intro⟩, step179747⟩, True.intro⟩, step179748⟩, step179749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112180 : Forces 13 101 11 [1,6,8,0,0,3,10,2,0,0,5,4] [] Required := by
  refine collision 0 3 5 8 15 ?_
  decide +kernel

theorem step112181 : Forces 13 101 11 [1,6,8,0,0,3,0,2,10,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e62268c41852082902),(1,p 0x192d4916a41324e62268841842082102)] ?_
  decide +kernel

theorem step112182 : Forces 13 101 11 [1,6,8,0,0,3,0,2,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step59731 : Forces 13 101 10 [1,6,8,0,0,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step112177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112178⟩, step112179⟩, True.intro⟩, step112180⟩, True.intro⟩, step112181⟩, step112182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27794 : Forces 13 101 9 [1,6,8,0,0,3,0,2,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step59731
  decide +kernel

theorem step112183 : Forces 13 101 11 [1,6,0,8,0,3,0,2,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112184 : Forces 13 101 11 [1,6,10,8,0,3,0,2,0,0,5,4] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0a92731120a40c51862883142),(238,p 0x65931282649cc4462903146),(714,p 0x32a94941320e61a3148),(477,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step112185 : Forces 13 101 11 [1,6,0,8,10,3,0,2,0,0,5,4] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step112186 : Forces 13 101 11 [1,6,0,8,0,3,10,2,0,0,5,4] [] Required := by
  refine priced 10003 [(161,p 0x1964c4a0624e312626414844618830c2),(162,p 0x1964c4a0624e312626414834618830c2),(161,p 0x1964c4a0624e2d2626414834618830c2),(242,p 0x65325281a314824318818c2),(726,p 0x194c94a0314a24318818c2)] ?_
  decide +kernel

theorem step112187 : Forces 13 101 11 [1,6,0,8,0,3,0,2,10,0,5,4] [] Required := by
  refine priced 9999 [(222,p 0x19314918a41524e622414834618830c2),(445,p 0x19314918a41324e622394834418820c2),(222,p 0x19314916a41324e61e314834418820c2),(333,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step179750 : Forces 13 101 12 [1,6,0,8,0,3,0,2,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179751 : Forces 13 101 12 [1,6,11,8,0,3,0,2,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179752 : Forces 13 101 12 [1,6,0,8,11,3,0,2,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179753 : Forces 13 101 12 [1,6,0,8,0,3,11,2,0,10,5,4] [] Required := by
  refine priced 10000 [(476,p 0x64c4a0624e31262641483c618830c2),(238,p 0x1325281a314824318818c2),(715,p 0x4c94a0314a24318818c2)] ?_
  decide +kernel

theorem step179754 : Forces 13 101 12 [1,6,0,8,0,3,0,2,11,10,5,4] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step112188 : Forces 13 101 11 [1,6,0,8,0,3,0,2,0,10,5,4] [] Required := by
  refine splitGap ?_ step179750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179751⟩, True.intro⟩, step179752⟩, True.intro⟩, step179753⟩, True.intro⟩, step179754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59732 : Forces 13 101 10 [1,6,0,8,0,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step112183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112184⟩, True.intro⟩, step112185⟩, True.intro⟩, step112186⟩, True.intro⟩, step112187⟩, step112188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27795 : Forces 13 101 9 [1,6,0,8,0,3,0,2,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step59732
  decide +kernel

theorem step112189 : Forces 13 101 11 [1,6,0,0,8,3,0,2,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step267664 : Forces 13 101 13 [1,6,10,0,8,3,0,2,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267665 : Forces 13 101 13 [1,6,10,12,8,3,0,2,0,0,5,4] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step267666 : Forces 13 101 13 [1,6,10,0,8,3,12,2,0,0,5,4] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step267667 : Forces 13 101 13 [1,6,10,0,8,3,0,2,12,0,5,4] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step267668 : Forces 13 101 13 [1,6,10,0,8,3,0,2,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step179755 : Forces 13 101 12 [1,6,10,0,8,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step267664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267665⟩, True.intro⟩, True.intro⟩, step267666⟩, True.intro⟩, step267667⟩, step267668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112190 : Forces 13 101 11 [1,6,10,0,8,3,0,2,0,0,5,4] [] Required := by
  refine advance 4 6 ?_ step179755
  decide +kernel

theorem step112191 : Forces 13 101 11 [1,6,0,10,8,3,0,2,0,0,5,4] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step112192 : Forces 13 101 11 [1,6,0,0,8,3,10,2,0,0,5,4] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112193 : Forces 13 101 11 [1,6,0,0,8,3,0,2,10,0,5,4] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41728e612729134618830c2),(1429,p 0xa52818c6)] ?_
  decide +kernel

theorem step267669 : Forces 13 101 13 [1,6,0,0,8,3,0,2,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step267670 : Forces 13 101 13 [1,6,12,0,8,3,0,2,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step267671 : Forces 13 101 13 [1,6,0,12,8,3,0,2,0,10,5,4] [] Required := by
  refine priced 9997 [(625,p 0x64c4a0b92730939441c834618830c2),(208,p 0x64c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step267672 : Forces 13 101 13 [1,6,0,0,8,3,12,2,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step267673 : Forces 13 101 13 [1,6,0,0,8,3,0,2,12,10,5,4] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step179756 : Forces 13 101 12 [1,6,0,0,8,3,0,2,0,10,5,4] [] Required := by
  refine splitGap ?_ step267669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267670⟩, step267671⟩, True.intro⟩, True.intro⟩, step267672⟩, True.intro⟩, step267673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112194 : Forces 13 101 11 [1,6,0,0,8,3,0,2,0,10,5,4] [] Required := by
  refine advance 4 6 ?_ step179756
  decide +kernel

theorem step59733 : Forces 13 101 10 [1,6,0,0,8,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step112189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112190⟩, step112191⟩, True.intro⟩, True.intro⟩, step112192⟩, True.intro⟩, step112193⟩, step112194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27796 : Forces 13 101 9 [1,6,0,0,8,3,0,2,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step59733
  decide +kernel

theorem step27797 : Forces 13 101 9 [1,6,0,0,0,3,8,2,0,0,5,4] [] Required := by
  refine priced 9999 [(217,p 0x32c98940c49c524c4512c518828c2),(725,p 0x32a94940949c4a4c44d24418820c2),(145,p 0x1954a4a04a4e34b24418820c2),(942,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step27798 : Forces 13 101 9 [1,6,0,0,0,3,0,2,8,0,5,4] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4cd34618830c2),(371,p 0x32629231482649cc44d34418820c2),(370,p 0x325a922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step112195 : Forces 13 101 11 [1,6,0,0,0,3,0,2,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112196 : Forces 13 101 11 [1,6,10,0,0,3,0,2,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step179757 : Forces 13 101 12 [1,6,0,10,0,3,0,2,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179758 : Forces 13 101 12 [1,6,11,10,0,3,0,2,0,8,5,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267674 : Forces 13 101 13 [1,6,0,10,11,3,0,2,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267675 : Forces 13 101 13 [1,6,12,10,11,3,0,2,0,8,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step267676 : Forces 13 101 13 [1,6,0,10,11,3,12,2,0,8,5,4] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step267677 : Forces 13 101 13 [1,6,0,10,11,3,0,2,12,8,5,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step179759 : Forces 13 101 12 [1,6,0,10,11,3,0,2,0,8,5,4] [] Required := by
  refine splitGap ?_ step267674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267676⟩, True.intro⟩, step267677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179760 : Forces 13 101 12 [1,6,0,10,0,3,11,2,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step179761 : Forces 13 101 12 [1,6,0,10,0,3,0,2,11,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112197 : Forces 13 101 11 [1,6,0,10,0,3,0,2,0,8,5,4] [] Required := by
  refine splitGap ?_ step179757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179758⟩, True.intro⟩, step179759⟩, True.intro⟩, step179760⟩, True.intro⟩, step179761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112198 : Forces 13 101 11 [1,6,0,0,10,3,0,2,0,8,5,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step112199 : Forces 13 101 11 [1,6,0,0,0,3,10,2,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step112200 : Forces 13 101 11 [1,6,0,0,0,3,0,2,10,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59734 : Forces 13 101 10 [1,6,0,0,0,3,0,2,0,8,5,4] [] Required := by
  refine splitGap ?_ step112195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112196⟩, step112197⟩, step112198⟩, True.intro⟩, step112199⟩, True.intro⟩, step112200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27799 : Forces 13 101 9 [1,6,0,0,0,3,0,2,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step59734
  decide +kernel

theorem step12710 : Forces 13 101 8 [1,6,0,0,0,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step27793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27794⟩, step27795⟩, step27796⟩, True.intro⟩, step27797⟩, True.intro⟩, step27798⟩, step27799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5776 : Forces 13 101 7 [1,6,0,0,0,3,0,2,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step12710
  decide +kernel

theorem step5777 : Forces 13 101 7 [1,0,6,0,0,3,0,2,0,0,5,4] [] Required := by
  refine priced 10000 [(345,p 0x65931282649cc44d18831a3082),(517,p 0x6592d282649cc44d1883122082),(172,p 0x65525282241cc34910830e1882),(518,p 0x65325282241cc34910830e1882),(172,p 0x65325281e39cc34910830e1882)] ?_
  decide +kernel

theorem step5778 : Forces 13 101 7 [1,0,0,6,0,3,0,2,0,0,5,4] [] Required := by
  refine priced 10002 [(313,p 0x65931282e51cc44829069a3082),(312,p 0x65931282a49cc4482906922082),(625,p 0x65529282241cc3462904922082)] ?_
  decide +kernel

theorem step5779 : Forces 13 101 7 [1,0,0,0,6,3,0,2,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step5780 : Forces 13 101 7 [1,0,0,0,0,3,6,2,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step5781 : Forces 13 101 7 [1,0,0,0,0,3,0,2,6,0,5,4] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step12711 : Forces 13 101 8 [1,0,0,0,0,3,0,2,0,6,5,4] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step112201 : Forces 13 101 11 [1,7,0,0,0,3,0,2,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112202 : Forces 13 101 11 [1,7,10,0,0,3,0,2,0,6,5,4] [] Required := by
  refine priced 10000 [(714,p 0xc98941120e62268a41842082102),(1429,p 0x2a4a504483986962106),(714,p 0x162108)] ?_
  decide +kernel

theorem step267678 : Forces 13 101 13 [1,7,0,10,0,3,0,2,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357256 : Forces 13 101 14 [1,7,12,10,0,3,0,2,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step408022 : Forces 13 101 15 [1,7,12,10,13,3,0,2,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408023 : Forces 13 101 15 [1,7,12,10,13,3,14,2,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step408024 : Forces 13 101 15 [1,7,12,10,13,3,0,2,14,6,5,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step357257 : Forces 13 101 14 [1,7,12,10,13,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step408022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408023⟩, True.intro⟩, step408024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357258 : Forces 13 101 14 [1,7,12,10,0,3,13,2,0,6,5,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357259 : Forces 13 101 14 [1,7,12,10,0,3,0,2,13,6,5,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267679 : Forces 13 101 13 [1,7,12,10,0,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step357256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357257⟩, True.intro⟩, step357258⟩, True.intro⟩, step357259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267680 : Forces 13 101 13 [1,7,0,10,12,3,0,2,0,6,5,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step267681 : Forces 13 101 13 [1,7,0,10,0,3,12,2,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step267682 : Forces 13 101 13 [1,7,0,10,0,3,0,2,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179762 : Forces 13 101 12 [1,7,0,10,0,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step267678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267679⟩, True.intro⟩, step267680⟩, True.intro⟩, step267681⟩, True.intro⟩, step267682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112203 : Forces 13 101 11 [1,7,0,10,0,3,0,2,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step179762
  decide +kernel

theorem step267683 : Forces 13 101 13 [1,7,0,0,10,3,0,2,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408025 : Forces 13 101 15 [1,7,12,0,10,3,0,2,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445081 : Forces 13 101 17 [1,7,12,14,10,3,0,2,0,6,5,4] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445082 : Forces 13 101 17 [1,7,12,14,10,3,16,2,0,6,5,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step445083 : Forces 13 101 17 [1,7,12,14,10,3,0,2,16,6,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step433806 : Forces 13 101 16 [1,7,12,14,10,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step445081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445082⟩, True.intro⟩, step445083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408026 : Forces 13 101 15 [1,7,12,14,10,3,0,2,0,6,5,4] [] Required := by
  refine advance 9 12 ?_ step433806
  decide +kernel

theorem step408027 : Forces 13 101 15 [1,7,12,0,10,3,14,2,0,6,5,4] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step408028 : Forces 13 101 15 [1,7,12,0,10,3,0,2,14,6,5,4] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step357260 : Forces 13 101 14 [1,7,12,0,10,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step408025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408026⟩, True.intro⟩, True.intro⟩, step408027⟩, True.intro⟩, step408028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267684 : Forces 13 101 13 [1,7,12,0,10,3,0,2,0,6,5,4] [] Required := by
  refine advance 4 6 ?_ step357260
  decide +kernel

theorem step408029 : Forces 13 101 15 [1,7,0,12,10,3,0,2,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408030 : Forces 13 101 15 [1,7,14,12,10,3,0,2,0,6,5,4] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step408031 : Forces 13 101 15 [1,7,0,12,10,3,14,2,0,6,5,4] [] Required := by
  refine priced 10004 [(417,p 0x19312818938b4984a4a34618830c2),(1666,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408032 : Forces 13 101 15 [1,7,0,12,10,3,0,2,14,6,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step357261 : Forces 13 101 14 [1,7,0,12,10,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step408029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408031⟩, True.intro⟩, step408032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267685 : Forces 13 101 13 [1,7,0,12,10,3,0,2,0,6,5,4] [] Required := by
  refine advance 4 6 ?_ step357261
  decide +kernel

theorem step267686 : Forces 13 101 13 [1,7,0,0,10,3,12,2,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step267687 : Forces 13 101 13 [1,7,0,0,10,3,0,2,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step179763 : Forces 13 101 12 [1,7,0,0,10,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step267683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267684⟩, step267685⟩, True.intro⟩, True.intro⟩, step267686⟩, True.intro⟩, step267687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112204 : Forces 13 101 11 [1,7,0,0,10,3,0,2,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step179763
  decide +kernel

theorem step112205 : Forces 13 101 11 [1,7,0,0,0,3,10,2,0,6,5,4] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step112206 : Forces 13 101 11 [1,7,0,0,0,3,0,2,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59735 : Forces 13 101 10 [1,7,0,0,0,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step112201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112202⟩, step112203⟩, step112204⟩, True.intro⟩, step112205⟩, True.intro⟩, step112206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27800 : Forces 13 101 9 [1,7,0,0,0,3,0,2,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step59735
  decide +kernel

theorem step12712 : Forces 13 101 8 [1,7,0,0,0,3,0,2,0,6,5,4] [] Required := by
  refine advance 0 2 ?_ step27800
  decide +kernel

theorem step12713 : Forces 13 101 8 [1,0,7,0,0,3,0,2,0,6,5,4] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step12714 : Forces 13 101 8 [1,0,0,7,0,3,0,2,0,6,5,4] [] Required := by
  refine priced 9999 [(625,p 0x1931282649cc4482906922082),(625,p 0x1729282241cc3462904922082),(312,p 0x1325282241cc34629048e1882),(625,p 0xa1082)] ?_
  decide +kernel

theorem step12715 : Forces 13 101 8 [1,0,0,0,7,3,0,2,0,6,5,4] [] Required := by
  refine priced 10002 [(1000,p 0x1931282241cc20e51a6922082),(667,p 0x1525282241cc20e51a38e1882),(666,p 0xa1082)] ?_
  decide +kernel

theorem step12716 : Forces 13 101 8 [1,0,0,0,0,3,7,2,0,6,5,4] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12717 : Forces 13 101 8 [1,0,0,0,0,3,0,2,7,6,5,4] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5782 : Forces 13 101 7 [1,0,0,0,0,3,0,2,0,6,5,4] [] Required := by
  refine splitGap ?_ step12711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12712⟩, step12713⟩, step12714⟩, step12715⟩, True.intro⟩, step12716⟩, True.intro⟩, step12717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2198 : Forces 13 101 6 [1,0,0,0,0,3,0,2,0,0,5,4] [] Required := by
  refine splitGap ?_ step5775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5776⟩, step5777⟩, step5778⟩, step5779⟩, True.intro⟩, step5780⟩, True.intro⟩, step5781⟩, step5782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step694 : Forces 13 101 5 [1,0,0,0,0,3,0,2,0,0,0,4] [] Required := by
  refine splitGap ?_ step2190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2191⟩, step2192⟩, step2193⟩, step2194⟩, True.intro⟩, step2195⟩, True.intro⟩, step2196⟩, step2197⟩, step2198⟩, True.intro⟩
  decide +kernel

theorem step142 : Forces 13 101 4 [1,0,0,0,0,0,3,2,0,0,0,0] [] Required := by
  refine priced 10002 [(246,p 0xcb2cb262503127269a25962882),(529,p 0xcb2cb25a502d27268a25962882),(17,p 0xcb2ca64a502527227964922082),(106,p 0xcb2ca64a5025272279648e1882),(17,p 0xcb2ca64a5025272259648e1882),(317,p 0x1965925292259248e1882),(388,p 0x659294a1a59238e1882),(193,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step143 : Forces 13 101 4 [1,0,0,0,0,0,0,2,3,0,0,0] [] Required := by
  refine priced 10005 [(39,p 0xcb2c98a48c520cae99e5962882),(827,p 0xcb2c98a48c5209a689e5962882),(38,p 0xcb2c98a48c5209a689a5922082),(138,p 0xcb2c98a48c5209a689a4922082),(48,p 0xcb2c98a48c5209a66924922082),(56,p 0x64c5ac9a269238e1882),(219,p 0xc98b58631838e1882)] ?_
  decide +kernel

end Pure13L101
